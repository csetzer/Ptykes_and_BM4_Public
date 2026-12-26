SEG ?= seg
# extra checker options, e.g. SEG_FLAGS="--timeout 60" on a slower machine
SEG_FLAGS ?=
ENTRIES := XiTailOrdinalsCheck XiTailLPOCheck XiTailBridgeCheck \
           XiTailSequentialUpperCheck XiTailUpperCheck XiTailParserCheck \
           XiTailCheck XiRawGuardedCheck XiRankClassicalCheck ThetaOmegaCheck XiRankCheck \
           XiGapDev XiTailBoundaryCheck XiTailClassicalCheck \
           CEF3HexCheck XiLevelsCheck XiDerivativeCheck XiDerivativeBoundsCheck XiPromoteCheck \
           XiBlockCheck SystemFCheck BM4Check BM4AllCheck

# These are included in BM4AllCheck and can also be run separately.
BM4_PARTS := BM4ToXiCheck BM4ZeroCheck BM4OneCheck

.PHONY: check $(ENTRIES) $(BM4_PARTS)
check: $(ENTRIES)

$(ENTRIES) $(BM4_PARTS):
	"$(SEG)" $@.seg $(SEG_FLAGS)
