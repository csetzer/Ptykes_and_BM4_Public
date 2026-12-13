SEG ?= seg
ENTRIES := BM4Check BM4ToXiCheck XiTailOrdinalsCheck XiTailLPOCheck XiTailBridgeCheck \
           XiTailSequentialUpperCheck XiTailUpperCheck XiTailParserCheck \
           XiTailCheck XiRankClassicalCheck ThetaOmegaCheck XiRankCheck \
           XiGapDev XiTailBoundaryCheck XiTailClassicalCheck

.PHONY: check $(ENTRIES)
check: $(ENTRIES)

$(ENTRIES):
	"$(SEG)" $@.seg
