import TableA
namespace Pair
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem oka0 : Part fa tablea 1655 0 128 := part (by decide +kernel)
theorem oka128 : Part fa tablea 1655 128 256 := part (by decide +kernel)
theorem oka256 : Part fa tablea 1655 256 384 := part (by decide +kernel)
theorem oka384 : Part fa tablea 1655 384 512 := part (by decide +kernel)
theorem oka512 : Part fa tablea 1655 512 640 := part (by decide +kernel)
theorem oka640 : Part fa tablea 1655 640 768 := part (by decide +kernel)
theorem oka768 : Part fa tablea 1655 768 896 := part (by decide +kernel)
theorem oka896 : Part fa tablea 1655 896 1024 := part (by decide +kernel)
theorem oka1024 : Part fa tablea 1655 1024 1152 := part (by decide +kernel)
theorem oka1152 : Part fa tablea 1655 1152 1280 := part (by decide +kernel)
theorem oka1280 : Part fa tablea 1655 1280 1408 := part (by decide +kernel)
theorem oka1408 : Part fa tablea 1655 1408 1536 := part (by decide +kernel)
theorem oka1536 : Part fa tablea 1655 1536 1655 := part (by decide +kernel)
theorem chunkA0 : Part fa tablea 1655 0 1655 := (combine (combine (combine oka0 (combine oka128 oka256)) (combine oka384 (combine oka512 oka640))) (combine (combine oka768 (combine oka896 oka1024)) (combine (combine oka1152 oka1280) (combine oka1408 oka1536))))
end Pair
