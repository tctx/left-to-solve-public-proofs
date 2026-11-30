import K19DirectRemaining
namespace K19Middle.DirectRemaining
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem piece0 : (((Cut8.remaining.drop 0).take 32).all placed)=true := by decide +kernel
private theorem piece1 : (((Cut8.remaining.drop 32).take 32).all placed)=true := by decide +kernel
private theorem piece2 : (((Cut8.remaining.drop 64).take 32).all placed)=true := by decide +kernel
private theorem piece3 : (((Cut8.remaining.drop 96).take 32).all placed)=true := by decide +kernel
private theorem piece4 : (((Cut8.remaining.drop 128).take 32).all placed)=true := by decide +kernel
private theorem piece5 : (((Cut8.remaining.drop 160).take 32).all placed)=true := by decide +kernel
private theorem piece6 : (((Cut8.remaining.drop 192).take 32).all placed)=true := by decide +kernel
private theorem piece7 : (((Cut8.remaining.drop 224).take 32).all placed)=true := by decide +kernel
private theorem piece8 : (((Cut8.remaining.drop 256).take 32).all placed)=true := by decide +kernel
private theorem piece9 : (((Cut8.remaining.drop 288).take 32).all placed)=true := by decide +kernel
private theorem piece10 : (((Cut8.remaining.drop 320).take 32).all placed)=true := by decide +kernel
private theorem piece11 : (((Cut8.remaining.drop 352).take 32).all placed)=true := by decide +kernel
private theorem piece12 : (((Cut8.remaining.drop 384).take 32).all placed)=true := by decide +kernel
private theorem piece13 : (((Cut8.remaining.drop 416).take 32).all placed)=true := by decide +kernel
private theorem piece14 : (((Cut8.remaining.drop 448).take 32).all placed)=true := by decide +kernel
private theorem piece15 : (((Cut8.remaining.drop 480).take 32).all placed)=true := by decide +kernel
private theorem piece16 : (((Cut8.remaining.drop 512).take 32).all placed)=true := by decide +kernel
private theorem piece17 : (((Cut8.remaining.drop 544).take 32).all placed)=true := by decide +kernel
private theorem piece18 : (((Cut8.remaining.drop 576).take 32).all placed)=true := by decide +kernel
private theorem piece19 : (((Cut8.remaining.drop 608).take 32).all placed)=true := by decide +kernel
private theorem piece20 : (((Cut8.remaining.drop 640).take 32).all placed)=true := by decide +kernel
private theorem piece21 : (((Cut8.remaining.drop 672).take 32).all placed)=true := by decide +kernel
private theorem piece22 : (((Cut8.remaining.drop 704).take 32).all placed)=true := by decide +kernel
private theorem piece23 : (((Cut8.remaining.drop 736).take 32).all placed)=true := by decide +kernel
private theorem piece24 : (((Cut8.remaining.drop 768).take 32).all placed)=true := by decide +kernel
private theorem piece25 : (((Cut8.remaining.drop 800).take 32).all placed)=true := by decide +kernel
private theorem piece26 : (((Cut8.remaining.drop 832).take 32).all placed)=true := by decide +kernel
private theorem piece27 : (((Cut8.remaining.drop 864).take 32).all placed)=true := by decide +kernel
private theorem piece28 : (((Cut8.remaining.drop 896).take 32).all placed)=true := by decide +kernel
private theorem piece29 : (((Cut8.remaining.drop 928).take 32).all placed)=true := by decide +kernel
private theorem piece30 : (((Cut8.remaining.drop 960).take 32).all placed)=true := by decide +kernel
private theorem piece31 : (((Cut8.remaining.drop 992).take 32).all placed)=true := by decide +kernel
private theorem piece32 : (((Cut8.remaining.drop 1024).take 32).all placed)=true := by decide +kernel
private theorem piece33 : (((Cut8.remaining.drop 1056).take 32).all placed)=true := by decide +kernel
private theorem piece34 : (((Cut8.remaining.drop 1088).take 32).all placed)=true := by decide +kernel
theorem all_placed : pieces 35 Cut8.remaining=true := (Bool.and_eq_true_iff.mpr ⟨piece0,(Bool.and_eq_true_iff.mpr ⟨piece1,(Bool.and_eq_true_iff.mpr ⟨piece2,(Bool.and_eq_true_iff.mpr ⟨piece3,(Bool.and_eq_true_iff.mpr ⟨piece4,(Bool.and_eq_true_iff.mpr ⟨piece5,(Bool.and_eq_true_iff.mpr ⟨piece6,(Bool.and_eq_true_iff.mpr ⟨piece7,(Bool.and_eq_true_iff.mpr ⟨piece8,(Bool.and_eq_true_iff.mpr ⟨piece9,(Bool.and_eq_true_iff.mpr ⟨piece10,(Bool.and_eq_true_iff.mpr ⟨piece11,(Bool.and_eq_true_iff.mpr ⟨piece12,(Bool.and_eq_true_iff.mpr ⟨piece13,(Bool.and_eq_true_iff.mpr ⟨piece14,(Bool.and_eq_true_iff.mpr ⟨piece15,(Bool.and_eq_true_iff.mpr ⟨piece16,(Bool.and_eq_true_iff.mpr ⟨piece17,(Bool.and_eq_true_iff.mpr ⟨piece18,(Bool.and_eq_true_iff.mpr ⟨piece19,(Bool.and_eq_true_iff.mpr ⟨piece20,(Bool.and_eq_true_iff.mpr ⟨piece21,(Bool.and_eq_true_iff.mpr ⟨piece22,(Bool.and_eq_true_iff.mpr ⟨piece23,(Bool.and_eq_true_iff.mpr ⟨piece24,(Bool.and_eq_true_iff.mpr ⟨piece25,(Bool.and_eq_true_iff.mpr ⟨piece26,(Bool.and_eq_true_iff.mpr ⟨piece27,(Bool.and_eq_true_iff.mpr ⟨piece28,(Bool.and_eq_true_iff.mpr ⟨piece29,(Bool.and_eq_true_iff.mpr ⟨piece30,(Bool.and_eq_true_iff.mpr ⟨piece31,(Bool.and_eq_true_iff.mpr ⟨piece32,(Bool.and_eq_true_iff.mpr ⟨piece33,(Bool.and_eq_true_iff.mpr ⟨piece34,(by rfl)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
theorem classified {d : Nat} (h : d∈Cut8.remaining) :
    (LiteralKeys.keys11.has (KeyTree.key d)=true ∨ LiteralKeys.keys13.has (KeyTree.key d)=true) ∨
    ∃z∈K19FineTransport.boxes,z.1=d := covers all_placed d h
#print axioms classified
end K19Middle.DirectRemaining
