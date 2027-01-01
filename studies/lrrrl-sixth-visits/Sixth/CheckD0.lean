import TableD
namespace Sixth
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okd0 : Part fd tabled 1125 0 128 := part (by decide +kernel)
theorem okd128 : Part fd tabled 1125 128 256 := part (by decide +kernel)
theorem okd256 : Part fd tabled 1125 256 384 := part (by decide +kernel)
theorem okd384 : Part fd tabled 1125 384 512 := part (by decide +kernel)
theorem okd512 : Part fd tabled 1125 512 640 := part (by decide +kernel)
theorem okd640 : Part fd tabled 1125 640 768 := part (by decide +kernel)
theorem okd768 : Part fd tabled 1125 768 896 := part (by decide +kernel)
theorem okd896 : Part fd tabled 1125 896 1024 := part (by decide +kernel)
theorem okd1024 : Part fd tabled 1125 1024 1125 := part (by decide +kernel)
theorem chunkD0 : Part fd tabled 1125 0 1125 := (combine (combine (combine okd0 okd128) (combine okd256 okd384)) (combine (combine okd512 okd640) (combine okd768 (combine okd896 okd1024))))
end Sixth
