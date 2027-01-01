import CheckF0
namespace Nine
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem checkedF : Part Role.F tabF 1203 0 1203 := chunkF0
#print axioms checkedF
end Nine
