import Core
namespace Five
def side : Weights := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,1)]
def central : Weights := [(0,0),(1,0),(1,0),(1,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(0,1)]
def ff : Face := ⟨start [11,11,16,11] [8,7,6,9],stop [11,11,16,11],[[],[],central,[]],[1,1,1,1]⟩
def fg : Face := ⟨start [16,16,11,16] [10,7,8,9],stop [16,16,11,16],[central,side,[],side],[1,1,1,1]⟩
def fh : Face := ⟨start [11,16,16,16] [8,7,6,9],stop [11,16,16,16],[[],side,[],side],[1,1,1,1]⟩
end Five
