import TableG
namespace Five
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem okg49152 : Part fg tableg 49222 49152 49222 := part (by decide +kernel)
theorem chunkG49152 : Part fg tableg 49222 49152 49222 := okg49152
end Five
