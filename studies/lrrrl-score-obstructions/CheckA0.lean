import TableA
namespace Five
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem oka0 : Part fa tablea 1850 0 128 := part (by decide +kernel)
theorem oka128 : Part fa tablea 1850 128 256 := part (by decide +kernel)
theorem oka256 : Part fa tablea 1850 256 384 := part (by decide +kernel)
theorem oka384 : Part fa tablea 1850 384 512 := part (by decide +kernel)
theorem oka512 : Part fa tablea 1850 512 640 := part (by decide +kernel)
theorem oka640 : Part fa tablea 1850 640 768 := part (by decide +kernel)
theorem oka768 : Part fa tablea 1850 768 896 := part (by decide +kernel)
theorem oka896 : Part fa tablea 1850 896 1024 := part (by decide +kernel)
theorem oka1024 : Part fa tablea 1850 1024 1152 := part (by decide +kernel)
theorem oka1152 : Part fa tablea 1850 1152 1280 := part (by decide +kernel)
theorem oka1280 : Part fa tablea 1850 1280 1408 := part (by decide +kernel)
theorem oka1408 : Part fa tablea 1850 1408 1536 := part (by decide +kernel)
theorem oka1536 : Part fa tablea 1850 1536 1664 := part (by decide +kernel)
theorem oka1664 : Part fa tablea 1850 1664 1792 := part (by decide +kernel)
theorem oka1792 : Part fa tablea 1850 1792 1850 := part (by decide +kernel)
theorem chunkA0 : Part fa tablea 1850 0 1850 := (combine (combine (combine oka0 (combine oka128 oka256)) (combine (combine oka384 oka512) (combine oka640 oka768))) (combine (combine (combine oka896 oka1024) (combine oka1152 oka1280)) (combine (combine oka1408 oka1536) (combine oka1664 oka1792))))
end Five
