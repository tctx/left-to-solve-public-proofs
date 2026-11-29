import K19TerminalCensusCore
namespace K19Middle.DirectRemaining
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def b0 := (Cut8.remaining.drop 0).take 32
private theorem b0_ok : tally b0=⟨3,[]⟩ := by decide +kernel
private def b1 := (Cut8.remaining.drop 32).take 32
private theorem b1_ok : tally b1=⟨1,[]⟩ := by decide +kernel
private def b2 := (Cut8.remaining.drop 64).take 32
private theorem b2_ok : tally b2=⟨1,[]⟩ := by decide +kernel
private def b3 := (Cut8.remaining.drop 96).take 32
private theorem b3_ok : tally b3=⟨7,[]⟩ := by decide +kernel
private def b4 := (Cut8.remaining.drop 128).take 32
private theorem b4_ok : tally b4=⟨3,[65739, 67036, 69686]⟩ := by decide +kernel
private def b5 := (Cut8.remaining.drop 160).take 32
private theorem b5_ok : tally b5=⟨3,[78904]⟩ := by decide +kernel
private def b6 := (Cut8.remaining.drop 192).take 32
private theorem b6_ok : tally b6=⟨3,[97999]⟩ := by decide +kernel
private def b7 := (Cut8.remaining.drop 224).take 32
private theorem b7_ok : tally b7=⟨3,[]⟩ := by decide +kernel
private def b8 := (Cut8.remaining.drop 256).take 32
private theorem b8_ok : tally b8=⟨1,[]⟩ := by decide +kernel
private def b9 := (Cut8.remaining.drop 288).take 32
private theorem b9_ok : tally b9=⟨0,[]⟩ := by decide +kernel
private def b10 := (Cut8.remaining.drop 320).take 32
private theorem b10_ok : tally b10=⟨3,[160155]⟩ := by decide +kernel
private def b11 := (Cut8.remaining.drop 352).take 32
private theorem b11_ok : tally b11=⟨4,[]⟩ := by decide +kernel
private def b12 := (Cut8.remaining.drop 384).take 32
private theorem b12_ok : tally b12=⟨1,[]⟩ := by decide +kernel
private def b13 := (Cut8.remaining.drop 416).take 32
private theorem b13_ok : tally b13=⟨3,[209759]⟩ := by decide +kernel
private def b14 := (Cut8.remaining.drop 448).take 32
private theorem b14_ok : tally b14=⟨6,[215528]⟩ := by decide +kernel
private def b15 := (Cut8.remaining.drop 480).take 32
private theorem b15_ok : tally b15=⟨4,[235566, 237183]⟩ := by decide +kernel
private def b16 := (Cut8.remaining.drop 512).take 32
private theorem b16_ok : tally b16=⟨1,[]⟩ := by decide +kernel
private def b17 := (Cut8.remaining.drop 544).take 32
private theorem b17_ok : tally b17=⟨3,[264910, 270244]⟩ := by decide +kernel
private def b18 := (Cut8.remaining.drop 576).take 32
private theorem b18_ok : tally b18=⟨4,[]⟩ := by decide +kernel
private def b19 := (Cut8.remaining.drop 608).take 32
private theorem b19_ok : tally b19=⟨4,[300477]⟩ := by decide +kernel
private def b20 := (Cut8.remaining.drop 640).take 32
private theorem b20_ok : tally b20=⟨5,[311705, 312069, 313803]⟩ := by decide +kernel
private def b21 := (Cut8.remaining.drop 672).take 32
private theorem b21_ok : tally b21=⟨3,[325146]⟩ := by decide +kernel
private def b22 := (Cut8.remaining.drop 704).take 32
private theorem b22_ok : tally b22=⟨2,[]⟩ := by decide +kernel
private def b23 := (Cut8.remaining.drop 736).take 32
private theorem b23_ok : tally b23=⟨2,[]⟩ := by decide +kernel
private def b24 := (Cut8.remaining.drop 768).take 32
private theorem b24_ok : tally b24=⟨0,[]⟩ := by decide +kernel
private def b25 := (Cut8.remaining.drop 800).take 32
private theorem b25_ok : tally b25=⟨3,[]⟩ := by decide +kernel
private def b26 := (Cut8.remaining.drop 832).take 32
private theorem b26_ok : tally b26=⟨6,[407535]⟩ := by decide +kernel
private def b27 := (Cut8.remaining.drop 864).take 32
private theorem b27_ok : tally b27=⟨2,[]⟩ := by decide +kernel
private def b28 := (Cut8.remaining.drop 896).take 32
private theorem b28_ok : tally b28=⟨1,[433777]⟩ := by decide +kernel
private def b29 := (Cut8.remaining.drop 928).take 32
private theorem b29_ok : tally b29=⟨3,[]⟩ := by decide +kernel
private def b30 := (Cut8.remaining.drop 960).take 32
private theorem b30_ok : tally b30=⟨2,[]⟩ := by decide +kernel
private def b31 := (Cut8.remaining.drop 992).take 32
private theorem b31_ok : tally b31=⟨2,[]⟩ := by decide +kernel
private def b32 := (Cut8.remaining.drop 1024).take 32
private theorem b32_ok : tally b32=⟨1,[488928]⟩ := by decide +kernel
private def b33 := (Cut8.remaining.drop 1056).take 32
private theorem b33_ok : tally b33=⟨5,[518130]⟩ := by decide +kernel
private def b34 := (Cut8.remaining.drop 1088).take 32
private theorem b34_ok : tally b34=⟨0,[]⟩ := by decide +kernel
theorem exact_terminals : tally Cut8.remaining=⟨95,K19FineTransport.boxes.map Prod.fst⟩ := by
  have eq : Cut8.remaining=(((((b0++b1)++(b2++b3))++((b4++b5)++(b6++b7)))++(((b8++b9)++(b10++b11))++((b12++b13)++(b14++(b15++b16)))))++((((b17++b18)++(b19++b20))++((b21++b22)++(b23++(b24++b25))))++(((b26++b27)++(b28++b29))++((b30++b31)++(b32++(b33++b34)))))) := by rfl
  rw [eq]
  simp only [append,b0_ok,b1_ok,b2_ok,b3_ok,b4_ok,b5_ok,b6_ok,b7_ok,b8_ok,b9_ok,b10_ok,b11_ok,b12_ok,b13_ok,b14_ok,b15_ok,b16_ok,b17_ok,b18_ok,b19_ok,b20_ok,b21_ok,b22_ok,b23_ok,b24_ok,b25_ok,b26_ok,b27_ok,b28_ok,b29_ok,b30_ok,b31_ok,b32_ok,b33_ok,b34_ok]
  rfl
#print axioms exact_terminals
end K19Middle.DirectRemaining
