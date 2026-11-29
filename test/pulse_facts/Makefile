.PHONY: all clean

FSTAR_EXE ?= ../../tools/run-fstar.sh
CACHE_DIR ?= _cache

FSTAR_OPTIONS := --cache_checked_modules --cache_dir $(CACHE_DIR) \
                 --already_cached 'Prims,FStar,Pulse.Nolib,Pulse.Class,Pulse.Lib,PulseCore' \
                 --include $(CACHE_DIR)

# ObjectFacts, ShapeHierarchy and DeepHierarchy use the Pulse.Lib.CSharp support
# library (CA.alloc, CA.write), so they need the library on the include path; the
# others do not.
LIB_OPTIONS := --include ../../pulse --include ../../pulse/_cache

all: $(CACHE_DIR)/PulseFacts.fst.checked $(CACHE_DIR)/StructFacts.fst.checked \
     $(CACHE_DIR)/ObjectFacts.fst.checked $(CACHE_DIR)/InheritanceFacts.fst.checked \
     $(CACHE_DIR)/ShapeHierarchy.fst.checked $(CACHE_DIR)/DeepHierarchy.fst.checked \
     $(CACHE_DIR)/RecursiveFacts.fst.checked $(CACHE_DIR)/UserSpecFacts.fst.checked \
     $(CACHE_DIR)/SegmentFacts.fst.checked $(CACHE_DIR)/ConversionFacts.fst.checked \
     $(CACHE_DIR)/MatchFacts.fst.checked \
     $(CACHE_DIR)/GenericFacts.fst.checked $(CACHE_DIR)/StringFacts.fst.checked \
     $(CACHE_DIR)/GenericClassFacts.fst.checked $(CACHE_DIR)/CursorFacts.fst.checked \
     $(CACHE_DIR)/TreeCursorFacts.fst.checked $(CACHE_DIR)/NullFacts.fst.checked \
     $(CACHE_DIR)/SliceFacts.fst.checked $(CACHE_DIR)/ExceptionFacts.fst.checked \
     $(CACHE_DIR)/JaggedFacts.fst.checked $(CACHE_DIR)/SharedFacts.fst.checked \
     $(CACHE_DIR)/ThreadFacts.fst.checked \
     $(CACHE_DIR)/MailboxFacts.fst.checked $(CACHE_DIR)/MailboxValFacts.fst.checked \
     $(CACHE_DIR)/MailboxIsoFacts.fst.checked $(CACHE_DIR)/MailboxTagFacts.fst.checked \
     $(CACHE_DIR)/MailboxAskFacts.fst.checked

$(CACHE_DIR)/PulseFacts.fst.checked: PulseFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) PulseFacts.fst

$(CACHE_DIR)/ExceptionFacts.fst.checked: ExceptionFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) ExceptionFacts.fst

$(CACHE_DIR)/StructFacts.fst.checked: StructFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) StructFacts.fst

$(CACHE_DIR)/ObjectFacts.fst.checked: ObjectFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ObjectFacts.fst

$(CACHE_DIR)/InheritanceFacts.fst.checked: InheritanceFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) InheritanceFacts.fst

$(CACHE_DIR)/ShapeHierarchy.fst.checked: ShapeHierarchy.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ShapeHierarchy.fst

$(CACHE_DIR)/DeepHierarchy.fst.checked: DeepHierarchy.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) DeepHierarchy.fst

$(CACHE_DIR)/RecursiveFacts.fst.checked: RecursiveFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) RecursiveFacts.fst

$(CACHE_DIR)/MatchFacts.fst.checked: MatchFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) MatchFacts.fst

$(CACHE_DIR)/ConversionFacts.fst.checked: ConversionFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ConversionFacts.fst

$(CACHE_DIR)/SegmentFacts.fst.checked: SegmentFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) SegmentFacts.fst

$(CACHE_DIR)/NullFacts.fst.checked: NullFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) NullFacts.fst

$(CACHE_DIR)/SliceFacts.fst.checked: SliceFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) SliceFacts.fst

$(CACHE_DIR)/JaggedFacts.fst.checked: JaggedFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) JaggedFacts.fst

$(CACHE_DIR)/SharedFacts.fst.checked: SharedFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) SharedFacts.fst

$(CACHE_DIR)/ThreadFacts.fst.checked: ThreadFacts.fst $(CACHE_DIR)/SharedFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ThreadFacts.fst

$(CACHE_DIR)/MailboxFacts.fst.checked: MailboxFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) MailboxFacts.fst

$(CACHE_DIR)/UserSpecFacts.fst.checked: UserSpecFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) UserSpecFacts.fst

$(CACHE_DIR)/GenericFacts.fst.checked: GenericFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericFacts.fst

$(CACHE_DIR)/GenericClassFacts.fst.checked: GenericClassFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericClassFacts.fst

$(CACHE_DIR)/StringFacts.fst.checked: StringFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) StringFacts.fst

$(CACHE_DIR)/CursorFacts.fst.checked: CursorFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) CursorFacts.fst

$(CACHE_DIR)/TreeCursorFacts.fst.checked: TreeCursorFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) TreeCursorFacts.fst

clean:
	rm -rf $(CACHE_DIR)

$(CACHE_DIR)/MailboxValFacts.fst.checked: MailboxValFacts.fst $(CACHE_DIR)/SharedFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) MailboxValFacts.fst

$(CACHE_DIR)/MailboxIsoFacts.fst.checked: MailboxIsoFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) MailboxIsoFacts.fst

$(CACHE_DIR)/MailboxTagFacts.fst.checked: MailboxTagFacts.fst $(CACHE_DIR)/MailboxFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) MailboxTagFacts.fst

$(CACHE_DIR)/MailboxAskFacts.fst.checked: MailboxAskFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) MailboxAskFacts.fst
