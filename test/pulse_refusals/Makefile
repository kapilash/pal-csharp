.PHONY: all clean
all:
	@$(MAKE) -s -C ../.. build
	@python3 report.py
	@bash run.sh

clean:
	@rm -rf out
