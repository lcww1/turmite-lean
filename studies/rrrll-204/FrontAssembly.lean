import FrontReserve
import Advance
import FrontThreshold

namespace WordAnt.Frontier
open Sharp Discount
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem extendsOld (i : ℕ) (r : Row) (e : Interior.lookup i = some r) : lookup i = some r := by
  rw [lookup,cond_eq_ite]
  split
  · exact e
  next no =>
    have h : 4000000 ≤ i := by
      unfold Nat.blt at no
      exact le_of_not_gt (fun m => no (Nat.ble_eq_true_of_le m))
    rw [Interior.lookup,cond_eq_ite,ite_eq_right] at e
    swap
    · unfold Nat.blt
      intro y
      have := Nat.le_of_ble_eq_true y
      omega
    rw [Discount.far Interior.more _ _ rfl (by omega)] at e
    simp [nth] at e

theorem combined (old : Safe Interior.lookup) (checked : layer.all (validAll lookup) = true) : Safe lookup := by
  intro i r e
  rw [lookup,cond_eq_ite] at e
  split at e
  · exact Tighter.transportNew extendsOld le_rfl (old e)
  · exact nth_valid (Blocks.get_all rfl checked _ _) e

theorem gates : Gates lookup := by
  intro side v hv
  cases side <;> rcases hv with rfl|rfl
  · exact ⟨4000001,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨4000003,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨4000000,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨4000002,_,rfl,by decide +kernel,by decide +kernel⟩

/-- Limit peak memory by checking at most 1,024 rows per reduction. -/
private theorem mergeFloor {u v : Blocks} (a : u.all reserves = true)
    (b : v.all reserves = true) : (Blocks.n u v).all reserves = true := by
  simp only [Blocks.all, a, b, Bool.and_self]

private theorem vacantFloor : Blocks.x.all reserves = true := rfl

private theorem floor0 : Frontier.tile0.all reserves = true := by decide +kernel
private theorem floor64 : Frontier.tile64.all reserves = true := by decide +kernel
private theorem floor128 : Frontier.tile128.all reserves = true := by decide +kernel
private theorem floor192 : Frontier.tile192.all reserves = true := by decide +kernel
private theorem floor256 : Frontier.tile256.all reserves = true := by decide +kernel
private theorem floor320 : Frontier.tile320.all reserves = true := by decide +kernel
private theorem floor384 : Frontier.tile384.all reserves = true := by decide +kernel
private theorem floor448 : Frontier.tile448.all reserves = true := by decide +kernel
private theorem floor512 : Frontier.tile512.all reserves = true := by decide +kernel
private theorem floor576 : Frontier.tile576.all reserves = true := by decide +kernel
private theorem floor640 : Frontier.tile640.all reserves = true := by decide +kernel
private theorem floor704 : Frontier.tile704.all reserves = true := by decide +kernel
private theorem floor768 : Frontier.tile768.all reserves = true := by decide +kernel
private theorem floor832 : Frontier.tile832.all reserves = true := by decide +kernel
private theorem floor896 : Frontier.tile896.all reserves = true := by decide +kernel
private theorem floor960 : Frontier.tile960.all reserves = true := by decide +kernel
private theorem floor1024 : Frontier.tile1024.all reserves = true := by decide +kernel
private theorem floor1088 : Frontier.tile1088.all reserves = true := by decide +kernel
private theorem floor1152 : Frontier.tile1152.all reserves = true := by decide +kernel
private theorem floor1216 : Frontier.tile1216.all reserves = true := by decide +kernel
private theorem floor1280 : Frontier.tile1280.all reserves = true := by decide +kernel
private theorem floor1344 : Frontier.tile1344.all reserves = true := by decide +kernel
private theorem floor1408 : Frontier.tile1408.all reserves = true := by decide +kernel
private theorem floor1472 : Frontier.tile1472.all reserves = true := by decide +kernel
private theorem floor1536 : Frontier.tile1536.all reserves = true := by decide +kernel
private theorem floor1600 : Frontier.tile1600.all reserves = true := by decide +kernel
private theorem floor1664 : Frontier.tile1664.all reserves = true := by decide +kernel
private theorem floor1728 : Frontier.tile1728.all reserves = true := by decide +kernel
private theorem floor1792 : Frontier.tile1792.all reserves = true := by decide +kernel
private theorem floor1856 : Frontier.tile1856.all reserves = true := by decide +kernel
private theorem floor1920 : Frontier.tile1920.all reserves = true := by decide +kernel
private theorem floor1984 : Frontier.tile1984.all reserves = true := by decide +kernel
private theorem floor2048 : Frontier.tile2048.all reserves = true := by decide +kernel
private theorem floor2112 : Frontier.tile2112.all reserves = true := by decide +kernel
private theorem floor2176 : Frontier.tile2176.all reserves = true := by decide +kernel
private theorem floor2240 : Frontier.tile2240.all reserves = true := by decide +kernel
private theorem floor2304 : Frontier.tile2304.all reserves = true := by decide +kernel
private theorem floor2368 : Frontier.tile2368.all reserves = true := by decide +kernel
private theorem floor2432 : Frontier.tile2432.all reserves = true := by decide +kernel
private theorem floor2496 : Frontier.tile2496.all reserves = true := by decide +kernel
private theorem floor2560 : Frontier.tile2560.all reserves = true := by decide +kernel
private theorem floor2624 : Frontier.tile2624.all reserves = true := by decide +kernel
private theorem floor2688 : Frontier.tile2688.all reserves = true := by decide +kernel
private theorem floor2752 : Frontier.tile2752.all reserves = true := by decide +kernel
private theorem floor2816 : Frontier.tile2816.all reserves = true := by decide +kernel
private theorem floor2880 : Frontier.tile2880.all reserves = true := by decide +kernel
private theorem floor2944 : Frontier.tile2944.all reserves = true := by decide +kernel
private theorem floor3008 : Frontier.tile3008.all reserves = true := by decide +kernel
private theorem floor3072 : Frontier.tile3072.all reserves = true := by decide +kernel
private theorem floor3136 : Frontier.tile3136.all reserves = true := by decide +kernel
private theorem floor3200 : Frontier.tile3200.all reserves = true := by decide +kernel
private theorem floor3264 : Frontier.tile3264.all reserves = true := by decide +kernel
private theorem floor3328 : Frontier.tile3328.all reserves = true := by decide +kernel
private theorem floor3392 : Frontier.tile3392.all reserves = true := by decide +kernel
private theorem floor3456 : Frontier.tile3456.all reserves = true := by decide +kernel
private theorem floor3520 : Frontier.tile3520.all reserves = true := by decide +kernel
private theorem floor3584 : Frontier.tile3584.all reserves = true := by decide +kernel
private theorem floor3648 : Frontier.tile3648.all reserves = true := by decide +kernel
private theorem floor3712 : Frontier.tile3712.all reserves = true := by decide +kernel
private theorem floor3776 : Frontier.tile3776.all reserves = true := by decide +kernel
private theorem floor3840 : Frontier.tile3840.all reserves = true := by decide +kernel
private theorem floor3904 : Frontier.tile3904.all reserves = true := by decide +kernel
private theorem floor3968 : Frontier.tile3968.all reserves = true := by decide +kernel
private theorem floor4032 : Frontier.tile4032.all reserves = true := by decide +kernel
private theorem floor4096 : Frontier.tile4096.all reserves = true := by decide +kernel
private theorem floor4160 : Frontier.tile4160.all reserves = true := by decide +kernel
private theorem floor4224 : Frontier.tile4224.all reserves = true := by decide +kernel
private theorem floor4288 : Frontier.tile4288.all reserves = true := by decide +kernel
private theorem floor4352 : Frontier.tile4352.all reserves = true := by decide +kernel
private theorem floor4416 : Frontier.tile4416.all reserves = true := by decide +kernel
private theorem floor4480 : Frontier.tile4480.all reserves = true := by decide +kernel
private theorem floor4544 : Frontier.tile4544.all reserves = true := by decide +kernel
private theorem floor4608 : Frontier.tile4608.all reserves = true := by decide +kernel
private theorem floor4672 : Frontier.tile4672.all reserves = true := by decide +kernel
private theorem floor4736 : Frontier.tile4736.all reserves = true := by decide +kernel
private theorem floor4800 : Frontier.tile4800.all reserves = true := by decide +kernel
private theorem floor4864 : Frontier.tile4864.all reserves = true := by decide +kernel
private theorem floor4928 : Frontier.tile4928.all reserves = true := by decide +kernel
private theorem floor4992 : Frontier.tile4992.all reserves = true := by decide +kernel
private theorem floor5056 : Frontier.tile5056.all reserves = true := by decide +kernel
private theorem floor5120 : Frontier.tile5120.all reserves = true := by decide +kernel
private theorem floor5184 : Frontier.tile5184.all reserves = true := by decide +kernel
private theorem floor5248 : Frontier.tile5248.all reserves = true := by decide +kernel
private theorem floor5312 : Frontier.tile5312.all reserves = true := by decide +kernel
private theorem floor5376 : Frontier.tile5376.all reserves = true := by decide +kernel
private theorem floor5440 : Frontier.tile5440.all reserves = true := by decide +kernel
private theorem floor5504 : Frontier.tile5504.all reserves = true := by decide +kernel
private theorem floor5568 : Frontier.tile5568.all reserves = true := by decide +kernel
private theorem floor5632 : Frontier.tile5632.all reserves = true := by decide +kernel
private theorem floor5696 : Frontier.tile5696.all reserves = true := by decide +kernel
private theorem floor5760 : Frontier.tile5760.all reserves = true := by decide +kernel
private theorem floor5824 : Frontier.tile5824.all reserves = true := by decide +kernel
private theorem floor5888 : Frontier.tile5888.all reserves = true := by decide +kernel
private theorem floor5952 : Frontier.tile5952.all reserves = true := by decide +kernel
private theorem floor6016 : Frontier.tile6016.all reserves = true := by decide +kernel
private theorem floor6080 : Frontier.tile6080.all reserves = true := by decide +kernel
private theorem floor6144 : Frontier.tile6144.all reserves = true := by decide +kernel
private theorem floor6208 : Frontier.tile6208.all reserves = true := by decide +kernel
private theorem floor6272 : Frontier.tile6272.all reserves = true := by decide +kernel
private theorem floor6336 : Frontier.tile6336.all reserves = true := by decide +kernel
private theorem floor6400 : Frontier.tile6400.all reserves = true := by decide +kernel
private theorem floor6464 : Frontier.tile6464.all reserves = true := by decide +kernel
private theorem floor6528 : Frontier.tile6528.all reserves = true := by decide +kernel
private theorem floor6592 : Frontier.tile6592.all reserves = true := by decide +kernel
private theorem floor6656 : Frontier.tile6656.all reserves = true := by decide +kernel
private theorem floor6720 : Frontier.tile6720.all reserves = true := by decide +kernel
private theorem floor6784 : Frontier.tile6784.all reserves = true := by decide +kernel
private theorem floor6848 : Frontier.tile6848.all reserves = true := by decide +kernel
private theorem floor6912 : Frontier.tile6912.all reserves = true := by decide +kernel
private theorem floor6976 : Frontier.tile6976.all reserves = true := by decide +kernel
private theorem floor7040 : Frontier.tile7040.all reserves = true := by decide +kernel
private theorem floor7104 : Frontier.tile7104.all reserves = true := by decide +kernel
private theorem floor7168 : Frontier.tile7168.all reserves = true := by decide +kernel
private theorem floor7232 : Frontier.tile7232.all reserves = true := by decide +kernel
private theorem floor7296 : Frontier.tile7296.all reserves = true := by decide +kernel
private theorem floor7360 : Frontier.tile7360.all reserves = true := by decide +kernel
private theorem floor7424 : Frontier.tile7424.all reserves = true := by decide +kernel
private theorem floor7488 : Frontier.tile7488.all reserves = true := by decide +kernel
private theorem floor7552 : Frontier.tile7552.all reserves = true := by decide +kernel
private theorem floor7616 : Frontier.tile7616.all reserves = true := by decide +kernel
private theorem floor7680 : Frontier.tile7680.all reserves = true := by decide +kernel
private theorem floor7744 : Frontier.tile7744.all reserves = true := by decide +kernel
private theorem floor7808 : Frontier.tile7808.all reserves = true := by decide +kernel
private theorem floor7872 : Frontier.tile7872.all reserves = true := by decide +kernel
private theorem floor7936 : Frontier.tile7936.all reserves = true := by decide +kernel
private theorem floor8000 : Frontier.tile8000.all reserves = true := by decide +kernel
private theorem floor8064 : Frontier.tile8064.all reserves = true := by decide +kernel
private theorem floor8128 : Frontier.tile8128.all reserves = true := by decide +kernel
private theorem floor8192 : Frontier.tile8192.all reserves = true := by decide +kernel
private theorem floor8256 : Frontier.tile8256.all reserves = true := by decide +kernel
private theorem floor8320 : Frontier.tile8320.all reserves = true := by decide +kernel
private theorem floor8384 : Frontier.tile8384.all reserves = true := by decide +kernel
private theorem floor8448 : Frontier.tile8448.all reserves = true := by decide +kernel
private theorem floor8512 : Frontier.tile8512.all reserves = true := by decide +kernel
private theorem floor8576 : Frontier.tile8576.all reserves = true := by decide +kernel
private theorem floor8640 : Frontier.tile8640.all reserves = true := by decide +kernel
private theorem floor8704 : Frontier.tile8704.all reserves = true := by decide +kernel
private theorem floor8768 : Frontier.tile8768.all reserves = true := by decide +kernel
private theorem floor8832 : Frontier.tile8832.all reserves = true := by decide +kernel
private theorem floor8896 : Frontier.tile8896.all reserves = true := by decide +kernel
private theorem floor8960 : Frontier.tile8960.all reserves = true := by decide +kernel
private theorem floor9024 : Frontier.tile9024.all reserves = true := by decide +kernel
private theorem floor9088 : Frontier.tile9088.all reserves = true := by decide +kernel
private theorem floor9152 : Frontier.tile9152.all reserves = true := by decide +kernel
private theorem floor9216 : Frontier.tile9216.all reserves = true := by decide +kernel
private theorem floor9280 : Frontier.tile9280.all reserves = true := by decide +kernel
private theorem floor9344 : Frontier.tile9344.all reserves = true := by decide +kernel
private theorem floor9408 : Frontier.tile9408.all reserves = true := by decide +kernel
private theorem floor9472 : Frontier.tile9472.all reserves = true := by decide +kernel
private theorem floor9536 : Frontier.tile9536.all reserves = true := by decide +kernel
private theorem floor9600 : Frontier.tile9600.all reserves = true := by decide +kernel
private theorem floor9664 : Frontier.tile9664.all reserves = true := by decide +kernel
private theorem floor9728 : Frontier.tile9728.all reserves = true := by decide +kernel
private theorem floor9792 : Frontier.tile9792.all reserves = true := by decide +kernel
private theorem floor9856 : Frontier.tile9856.all reserves = true := by decide +kernel
private theorem floor9920 : Frontier.tile9920.all reserves = true := by decide +kernel
private theorem floor9984 : Frontier.tile9984.all reserves = true := by decide +kernel
private theorem floor10048 : Frontier.tile10048.all reserves = true := by decide +kernel
private theorem floor10112 : Frontier.tile10112.all reserves = true := by decide +kernel
private theorem floor10176 : Frontier.tile10176.all reserves = true := by decide +kernel
private theorem floor10240 : Frontier.tile10240.all reserves = true := by decide +kernel
private theorem floor10304 : Frontier.tile10304.all reserves = true := by decide +kernel
private theorem floor10368 : Frontier.tile10368.all reserves = true := by decide +kernel
private theorem floor10432 : Frontier.tile10432.all reserves = true := by decide +kernel
private theorem floor10496 : Frontier.tile10496.all reserves = true := by decide +kernel
private theorem floor10560 : Frontier.tile10560.all reserves = true := by decide +kernel
private theorem floor10624 : Frontier.tile10624.all reserves = true := by decide +kernel
private theorem floor10688 : Frontier.tile10688.all reserves = true := by decide +kernel
private theorem floor10752 : Frontier.tile10752.all reserves = true := by decide +kernel
private theorem floor10816 : Frontier.tile10816.all reserves = true := by decide +kernel
private theorem floor10880 : Frontier.tile10880.all reserves = true := by decide +kernel
private theorem floor10944 : Frontier.tile10944.all reserves = true := by decide +kernel
private theorem floor11008 : Frontier.tile11008.all reserves = true := by decide +kernel
private theorem floor11072 : Frontier.tile11072.all reserves = true := by decide +kernel
private theorem floor11136 : Frontier.tile11136.all reserves = true := by decide +kernel
private theorem floor11200 : Frontier.tile11200.all reserves = true := by decide +kernel
private theorem floor11264 : Frontier.tile11264.all reserves = true := by decide +kernel
private theorem floor11328 : Frontier.tile11328.all reserves = true := by decide +kernel
private theorem floor11392 : Frontier.tile11392.all reserves = true := by decide +kernel
private theorem floor11456 : Frontier.tile11456.all reserves = true := by decide +kernel
private theorem floor11520 : Frontier.tile11520.all reserves = true := by decide +kernel
private theorem floor11584 : Frontier.tile11584.all reserves = true := by decide +kernel
private theorem floor11648 : Frontier.tile11648.all reserves = true := by decide +kernel
private theorem floor11712 : Frontier.tile11712.all reserves = true := by decide +kernel
private theorem floor11776 : Frontier.tile11776.all reserves = true := by decide +kernel
private theorem floor11840 : Frontier.tile11840.all reserves = true := by decide +kernel
private theorem floor11904 : Frontier.tile11904.all reserves = true := by decide +kernel
private theorem floor11968 : Frontier.tile11968.all reserves = true := by decide +kernel
private theorem floor12032 : Frontier.tile12032.all reserves = true := by decide +kernel
private theorem floor12096 : Frontier.tile12096.all reserves = true := by decide +kernel
private theorem floor12160 : Frontier.tile12160.all reserves = true := by decide +kernel
private theorem floor12224 : Frontier.tile12224.all reserves = true := by decide +kernel
private theorem floor12288 : Frontier.tile12288.all reserves = true := by decide +kernel
private theorem floor12352 : Frontier.tile12352.all reserves = true := by decide +kernel
private theorem floor12416 : Frontier.tile12416.all reserves = true := by decide +kernel
private theorem floor12480 : Frontier.tile12480.all reserves = true := by decide +kernel
private theorem floor12544 : Frontier.tile12544.all reserves = true := by decide +kernel
private theorem floor12608 : Frontier.tile12608.all reserves = true := by decide +kernel
private theorem floor12672 : Frontier.tile12672.all reserves = true := by decide +kernel
private theorem floor12736 : Frontier.tile12736.all reserves = true := by decide +kernel
private theorem floor12800 : Frontier.tile12800.all reserves = true := by decide +kernel
private theorem floor12864 : Frontier.tile12864.all reserves = true := by decide +kernel
private theorem floor12928 : Frontier.tile12928.all reserves = true := by decide +kernel
private theorem floor12992 : Frontier.tile12992.all reserves = true := by decide +kernel
private theorem floor13056 : Frontier.tile13056.all reserves = true := by decide +kernel
private theorem floor13120 : Frontier.tile13120.all reserves = true := by decide +kernel
private theorem floor13184 : Frontier.tile13184.all reserves = true := by decide +kernel
private theorem floor13248 : Frontier.tile13248.all reserves = true := by decide +kernel
private theorem floor13312 : Frontier.tile13312.all reserves = true := by decide +kernel
private theorem floor13376 : Frontier.tile13376.all reserves = true := by decide +kernel
private theorem floor13440 : Frontier.tile13440.all reserves = true := by decide +kernel
private theorem floor13504 : Frontier.tile13504.all reserves = true := by decide +kernel
private theorem floor13568 : Frontier.tile13568.all reserves = true := by decide +kernel
private theorem floor13632 : Frontier.tile13632.all reserves = true := by decide +kernel
private theorem floor13696 : Frontier.tile13696.all reserves = true := by decide +kernel
private theorem floor13760 : Frontier.tile13760.all reserves = true := by decide +kernel
private theorem floor13824 : Frontier.tile13824.all reserves = true := by decide +kernel
private theorem floor13888 : Frontier.tile13888.all reserves = true := by decide +kernel
private theorem floor13952 : Frontier.tile13952.all reserves = true := by decide +kernel
private theorem floor14016 : Frontier.tile14016.all reserves = true := by decide +kernel
private theorem floor14080 : Frontier.tile14080.all reserves = true := by decide +kernel
private theorem floor14144 : Frontier.tile14144.all reserves = true := by decide +kernel
private theorem floor14208 : Frontier.tile14208.all reserves = true := by decide +kernel
private theorem floor14272 : Frontier.tile14272.all reserves = true := by decide +kernel
private theorem floor14336 : Frontier.tile14336.all reserves = true := by decide +kernel
private theorem floor14400 : Frontier.tile14400.all reserves = true := by decide +kernel
private theorem floor14464 : Frontier.tile14464.all reserves = true := by decide +kernel
private theorem floor14528 : Frontier.tile14528.all reserves = true := by decide +kernel
private theorem floor14592 : Frontier.tile14592.all reserves = true := by decide +kernel
private theorem floor14656 : Frontier.tile14656.all reserves = true := by decide +kernel
private theorem floor14720 : Frontier.tile14720.all reserves = true := by decide +kernel
private theorem floor14784 : Frontier.tile14784.all reserves = true := by decide +kernel
private theorem floor14848 : Frontier.tile14848.all reserves = true := by decide +kernel
private theorem floor14912 : Frontier.tile14912.all reserves = true := by decide +kernel
private theorem floor14976 : Frontier.tile14976.all reserves = true := by decide +kernel
private theorem floor15040 : Frontier.tile15040.all reserves = true := by decide +kernel
private theorem floor15104 : Frontier.tile15104.all reserves = true := by decide +kernel
private theorem floor15168 : Frontier.tile15168.all reserves = true := by decide +kernel
private theorem floor15232 : Frontier.tile15232.all reserves = true := by decide +kernel
private theorem floor15296 : Frontier.tile15296.all reserves = true := by decide +kernel
private theorem floor15360 : Frontier.tile15360.all reserves = true := by decide +kernel
private theorem floor15424 : Frontier.tile15424.all reserves = true := by decide +kernel
private theorem floor15488 : Frontier.tile15488.all reserves = true := by decide +kernel
private theorem floor15552 : Frontier.tile15552.all reserves = true := by decide +kernel
private theorem floor15616 : Frontier.tile15616.all reserves = true := by decide +kernel
private theorem floor15680 : Frontier.tile15680.all reserves = true := by decide +kernel
private theorem floor15744 : Frontier.tile15744.all reserves = true := by decide +kernel
private theorem floor15808 : Frontier.tile15808.all reserves = true := by decide +kernel
private theorem floor15872 : Frontier.tile15872.all reserves = true := by decide +kernel
private theorem floor15936 : Frontier.tile15936.all reserves = true := by decide +kernel
private theorem floor16000 : Frontier.tile16000.all reserves = true := by decide +kernel
private theorem floor16064 : Frontier.tile16064.all reserves = true := by decide +kernel
private theorem floor16128 : Frontier.tile16128.all reserves = true := by decide +kernel
private theorem floor16192 : Frontier.tile16192.all reserves = true := by decide +kernel
private theorem floor16256 : Frontier.tile16256.all reserves = true := by decide +kernel
private theorem floor16320 : Frontier.tile16320.all reserves = true := by decide +kernel
private theorem floor16384 : Frontier.tile16384.all reserves = true := by decide +kernel
private theorem floor16448 : Frontier.tile16448.all reserves = true := by decide +kernel
private theorem floor16512 : Frontier.tile16512.all reserves = true := by decide +kernel
private theorem floor16576 : Frontier.tile16576.all reserves = true := by decide +kernel
private theorem floor16640 : Frontier.tile16640.all reserves = true := by decide +kernel
private theorem floor16704 : Frontier.tile16704.all reserves = true := by decide +kernel
private theorem floor16768 : Frontier.tile16768.all reserves = true := by decide +kernel
private theorem floor16832 : Frontier.tile16832.all reserves = true := by decide +kernel
theorem extraLow : Frontier.layer.all reserves = true :=
  (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor0 floor64) (mergeFloor floor128 floor192)) (mergeFloor (mergeFloor floor256 floor320) (mergeFloor floor384 floor448))) (mergeFloor (mergeFloor (mergeFloor floor512 floor576) (mergeFloor floor640 floor704)) (mergeFloor (mergeFloor floor768 floor832) (mergeFloor floor896 floor960)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor1024 floor1088) (mergeFloor floor1152 floor1216)) (mergeFloor (mergeFloor floor1280 floor1344) (mergeFloor floor1408 floor1472))) (mergeFloor (mergeFloor (mergeFloor floor1536 floor1600) (mergeFloor floor1664 floor1728)) (mergeFloor (mergeFloor floor1792 floor1856) (mergeFloor floor1920 floor1984))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor2048 floor2112) (mergeFloor floor2176 floor2240)) (mergeFloor (mergeFloor floor2304 floor2368) (mergeFloor floor2432 floor2496))) (mergeFloor (mergeFloor (mergeFloor floor2560 floor2624) (mergeFloor floor2688 floor2752)) (mergeFloor (mergeFloor floor2816 floor2880) (mergeFloor floor2944 floor3008)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor3072 floor3136) (mergeFloor floor3200 floor3264)) (mergeFloor (mergeFloor floor3328 floor3392) (mergeFloor floor3456 floor3520))) (mergeFloor (mergeFloor (mergeFloor floor3584 floor3648) (mergeFloor floor3712 floor3776)) (mergeFloor (mergeFloor floor3840 floor3904) (mergeFloor floor3968 floor4032)))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor4096 floor4160) (mergeFloor floor4224 floor4288)) (mergeFloor (mergeFloor floor4352 floor4416) (mergeFloor floor4480 floor4544))) (mergeFloor (mergeFloor (mergeFloor floor4608 floor4672) (mergeFloor floor4736 floor4800)) (mergeFloor (mergeFloor floor4864 floor4928) (mergeFloor floor4992 floor5056)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor5120 floor5184) (mergeFloor floor5248 floor5312)) (mergeFloor (mergeFloor floor5376 floor5440) (mergeFloor floor5504 floor5568))) (mergeFloor (mergeFloor (mergeFloor floor5632 floor5696) (mergeFloor floor5760 floor5824)) (mergeFloor (mergeFloor floor5888 floor5952) (mergeFloor floor6016 floor6080))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor6144 floor6208) (mergeFloor floor6272 floor6336)) (mergeFloor (mergeFloor floor6400 floor6464) (mergeFloor floor6528 floor6592))) (mergeFloor (mergeFloor (mergeFloor floor6656 floor6720) (mergeFloor floor6784 floor6848)) (mergeFloor (mergeFloor floor6912 floor6976) (mergeFloor floor7040 floor7104)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor7168 floor7232) (mergeFloor floor7296 floor7360)) (mergeFloor (mergeFloor floor7424 floor7488) (mergeFloor floor7552 floor7616))) (mergeFloor (mergeFloor (mergeFloor floor7680 floor7744) (mergeFloor floor7808 floor7872)) (mergeFloor (mergeFloor floor7936 floor8000) (mergeFloor floor8064 floor8128))))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor8192 floor8256) (mergeFloor floor8320 floor8384)) (mergeFloor (mergeFloor floor8448 floor8512) (mergeFloor floor8576 floor8640))) (mergeFloor (mergeFloor (mergeFloor floor8704 floor8768) (mergeFloor floor8832 floor8896)) (mergeFloor (mergeFloor floor8960 floor9024) (mergeFloor floor9088 floor9152)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor9216 floor9280) (mergeFloor floor9344 floor9408)) (mergeFloor (mergeFloor floor9472 floor9536) (mergeFloor floor9600 floor9664))) (mergeFloor (mergeFloor (mergeFloor floor9728 floor9792) (mergeFloor floor9856 floor9920)) (mergeFloor (mergeFloor floor9984 floor10048) (mergeFloor floor10112 floor10176))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor10240 floor10304) (mergeFloor floor10368 floor10432)) (mergeFloor (mergeFloor floor10496 floor10560) (mergeFloor floor10624 floor10688))) (mergeFloor (mergeFloor (mergeFloor floor10752 floor10816) (mergeFloor floor10880 floor10944)) (mergeFloor (mergeFloor floor11008 floor11072) (mergeFloor floor11136 floor11200)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor11264 floor11328) (mergeFloor floor11392 floor11456)) (mergeFloor (mergeFloor floor11520 floor11584) (mergeFloor floor11648 floor11712))) (mergeFloor (mergeFloor (mergeFloor floor11776 floor11840) (mergeFloor floor11904 floor11968)) (mergeFloor (mergeFloor floor12032 floor12096) (mergeFloor floor12160 floor12224)))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor12288 floor12352) (mergeFloor floor12416 floor12480)) (mergeFloor (mergeFloor floor12544 floor12608) (mergeFloor floor12672 floor12736))) (mergeFloor (mergeFloor (mergeFloor floor12800 floor12864) (mergeFloor floor12928 floor12992)) (mergeFloor (mergeFloor floor13056 floor13120) (mergeFloor floor13184 floor13248)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor13312 floor13376) (mergeFloor floor13440 floor13504)) (mergeFloor (mergeFloor floor13568 floor13632) (mergeFloor floor13696 floor13760))) (mergeFloor (mergeFloor (mergeFloor floor13824 floor13888) (mergeFloor floor13952 floor14016)) (mergeFloor (mergeFloor floor14080 floor14144) (mergeFloor floor14208 floor14272))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor14336 floor14400) (mergeFloor floor14464 floor14528)) (mergeFloor (mergeFloor floor14592 floor14656) (mergeFloor floor14720 floor14784))) (mergeFloor (mergeFloor (mergeFloor floor14848 floor14912) (mergeFloor floor14976 floor15040)) (mergeFloor (mergeFloor floor15104 floor15168) (mergeFloor floor15232 floor15296)))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor15360 floor15424) (mergeFloor floor15488 floor15552)) (mergeFloor (mergeFloor floor15616 floor15680) (mergeFloor floor15744 floor15808))) (mergeFloor (mergeFloor (mergeFloor floor15872 floor15936) (mergeFloor floor16000 floor16064)) (mergeFloor (mergeFloor floor16128 floor16192) (mergeFloor floor16256 floor16320)))))))) (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor (mergeFloor floor16384 floor16448) (mergeFloor floor16512 floor16576)) (mergeFloor (mergeFloor floor16640 floor16704) (mergeFloor floor16768 floor16832))) vacantFloor) vacantFloor) vacantFloor) vacantFloor) vacantFloor))

theorem safeBudget {i : ℕ} {r : Row} (e : lookup i = some r) : enough r = true := by
  have aux {l : List Row} {j : ℕ} (k : reserves l = true) (h : nth l j = some r) : enough r = true := by
    apply List.all_eq_true.mp k
    clear k
    induction l generalizing j with
    | nil => simp [nth] at h
    | cons u l ih =>
      cases j with
      | zero => simp only [nth, Option.some.injEq] at h; subst u; exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (ih h)
  rw [lookup,cond_eq_ite] at e
  split at e
  · rw [Interior.lookup,cond_eq_ite] at e
    split at e
    · rw [Tighter.lookup,cond_eq_ite] at e
      split at e
      · rw [Discount.lookup,cond_eq_ite] at e
        split at e
        · exact aux (Blocks.get_all rfl initialFloor _ _) e
        · exact aux (Blocks.get_all rfl discountFloor _ _) e
      · exact aux (Blocks.get_all rfl tighterFloor _ _) e
    · exact aux (Blocks.get_all rfl interiorFloor _ _) e
  · exact aux (Blocks.get_all rfl extraLow _ _) e

theorem verifiedOf (old : Safe Interior.lookup) (checked : layer.all (validAll lookup) = true) : Verified lookup :=
  ⟨combined old checked,gates,safeBudget⟩

end WordAnt.Frontier
