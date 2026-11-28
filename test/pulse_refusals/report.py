import json
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PALCS = ROOT / "src/Pal.Tool/bin/Debug/net10.0/palcs"
GENERATED = [
    "module ReportFixture",
    "  let _ = t0; \t",
    " \t",
    "  let t1 = func_Write a;",
    "  let t2 = func_Read a;",
]


def source(line):
    return {
        "file": "Fixture.cs",
        "range": {
            "start": {"line": line - 1, "character": 0},
            "end": {"line": line - 1, "character": 1},
        },
    }


def span(start_line, start_col, end_line, end_col):
    return {
        "file_name": "ReportFixture.fst",
        "start_pos": {"line": start_line, "col": start_col},
        "end_pos": {"line": end_line, "col": end_col},
    }


class ReportRanges(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="pal-report-")
        self.addCleanup(temporary.cleanup)
        self.output = Path(temporary.name)
        self.generated = self.output / "ReportFixture.fst"
        self.generated.write_text("\n".join(GENERATED) + "\n")
        (self.output / "line_map.json").write_text(json.dumps([{
            "file": self.generated.name,
            "fallback": source(1),
            "lines": [
                {"line": 2, "source": source(10)},
                {"line": 4, "source": source(20)},
                {"line": 5, "source": source(30)},
            ],
        }]))

    def report(self, use, definition=None, level="Error"):
        message = {
            "level": level,
            "range": {"use": use, "def": definition or use},
            "msg": ["permission mismatch"],
        }
        result = subprocess.run(
            [str(PALCS), "report", "-q", "-o", str(self.output)],
            input=json.dumps(message) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        return result.stderr.strip()

    def error_at(self, line):
        return f"Fixture.cs({line},1): error PALCS0600: permission mismatch"

    def test_whitespace_before_call(self):
        for column in (len(GENERATED[1].rstrip()), len(GENERATED[1])):
            with self.subTest(column=column):
                self.assertEqual(
                    self.error_at(20),
                    self.report(span(2, column, 4, len(GENERATED[3]))),
                )

    def test_broad_range_keeps_first_token_not_last_statement(self):
        self.assertEqual(
            self.error_at(10),
            self.report(span(2, 2, 5, len(GENERATED[4]))),
        )

    def test_end_position_is_exclusive(self):
        for end_column, expected in ((0, 10), (2, 10), (3, 20)):
            with self.subTest(end_column=end_column):
                self.assertEqual(
                    self.error_at(expected),
                    self.report(span(2, len(GENERATED[1]), 4, end_column)),
                )

    def test_use_range_still_precedes_definition_range(self):
        self.assertEqual(
            self.error_at(20),
            self.report(
                span(2, len(GENERATED[1]), 4, len(GENERATED[3])),
                span(5, 2, 5, len(GENERATED[4])),
            ),
        )

    def test_missing_generated_source_keeps_original_mapping(self):
        self.generated.unlink()
        self.assertEqual(
            self.error_at(10),
            self.report(span(2, len(GENERATED[1]), 4, len(GENERATED[3]))),
        )

    def test_incomplete_or_invalid_range_keeps_original_mapping(self):
        incomplete = span(2, len(GENERATED[1]), 4, len(GENERATED[3]))
        del incomplete["end_pos"]["col"]
        for location in (
            incomplete,
            span(2, len(GENERATED[1]) + 1, 4, len(GENERATED[3])),
            span(2, len(GENERATED[1]), 6, 0),
        ):
            with self.subTest(location=location):
                self.assertEqual(self.error_at(10), self.report(location))

    def test_fallback_does_not_move_to_later_statement(self):
        self.assertEqual(
            self.error_at(1),
            self.report(span(1, 0, 5, len(GENERATED[4]))),
        )
        self.assertEqual(
            "ReportFixture.fst(1,0): warning: permission mismatch",
            self.report(span(1, 0, 5, len(GENERATED[4])), level="Warning"),
        )


if __name__ == "__main__":
    unittest.main()
