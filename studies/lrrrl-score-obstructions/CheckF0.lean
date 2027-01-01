import TableF
namespace Five
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okf0 : Part ff tablef 1974 0 128 := part (by decide +kernel)
theorem okf128 : Part ff tablef 1974 128 256 := part (by decide +kernel)
theorem okf256 : Part ff tablef 1974 256 384 := part (by decide +kernel)
theorem okf384 : Part ff tablef 1974 384 512 := part (by decide +kernel)
theorem okf512 : Part ff tablef 1974 512 640 := part (by decide +kernel)
theorem okf640 : Part ff tablef 1974 640 768 := part (by decide +kernel)
theorem okf768 : Part ff tablef 1974 768 896 := part (by decide +kernel)
theorem okf896 : Part ff tablef 1974 896 1024 := part (by decide +kernel)
theorem okf1024 : Part ff tablef 1974 1024 1152 := part (by decide +kernel)
theorem okf1152 : Part ff tablef 1974 1152 1280 := part (by decide +kernel)
theorem okf1280 : Part ff tablef 1974 1280 1408 := part (by decide +kernel)
theorem okf1408 : Part ff tablef 1974 1408 1536 := part (by decide +kernel)
theorem okf1536 : Part ff tablef 1974 1536 1664 := part (by decide +kernel)
theorem okf1664 : Part ff tablef 1974 1664 1792 := part (by decide +kernel)
theorem okf1792 : Part ff tablef 1974 1792 1920 := part (by decide +kernel)
theorem okf1920 : Part ff tablef 1974 1920 1974 := part (by decide +kernel)
theorem chunkF0 : Part ff tablef 1974 0 1974 := (combine (combine (combine (combine okf0 okf128) (combine okf256 okf384)) (combine (combine okf512 okf640) (combine okf768 okf896))) (combine (combine (combine okf1024 okf1152) (combine okf1280 okf1408)) (combine (combine okf1536 okf1664) (combine okf1792 okf1920))))
end Five
