import K19BandProduct
import K19MandatoryKernel

/-! Transfer exact mandatory group masses into eight integer intervals for the normalized ratio. -/
namespace K19Mandatory
open JointSearch

def bounds : List (Nat × Nat) := [(18446744073439116160, 18456461007854381182), (19061015066811886294, 19071055572197243016), (21188408223485684403, 21199569346117032917), (21893975803086039555, 21905508587719360513), (31068200544924598844, 31084565908120102967), (32102762217973474860, 32119672542813300865), (35685740166055661149, 35704537846296117761), (36874064510645732984, 36893488147955974145)]

def groups : List (List Nat) := [[3,5,19],[7,223,1783],[31,991],[4111]]

def covered (p : ℚ × ℚ) (w : Nat × Nat) : Bool :=
  decide (((w.1:ℚ)+width)/scale ≤ p.1-radius ∧ 0 < p.2-radius ∧
    2 ≤ (p.2-radius)*((w.2:ℚ)/scale))

set_option maxRecDepth 16000 in
theorem cover_rows :
    (rowMasses groups).all (fun p=>bounds.any (covered p))=true := by decide +kernel

set_option maxHeartbeats 1800000 in
private theorem accepts {n : Nat} {w : Nat × Nat}
    (mem : w∈bounds) (lo : w.1≤n) (hi : n≤w.2) : accept n=true := by
  simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [accept] at * <;>
    (repeat' split) <;> simp only [decide_eq_true_eq] <;> omega

theorem regular_iff (v : State) : regular v=true ↔
    (scale<v.lo ∧ v.hi<2*scale) ∧ v.hi≤v.lo+width := by simp [regular]

theorem accept_of_ratio {lo hi : Nat} {r : ℚ} (regular : regular ⟨lo,hi⟩=true)
    (box : (lo:ℚ)/scale ≤ r ∧ r ≤ (hi:ℚ)/scale)
    (p : ℚ × ℚ) (mem : p∈rowMasses groups)
    (pass : p.1 < r+radius ∧ p.2 < 2/r+radius) : accept lo=true := by
  obtain ⟨w,wm,cv⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover_rows p mem)
  simp only [covered,decide_eq_true_eq] at cv
  rw [regular_iff] at regular
  have sc : (0:ℚ)<scale := by decide
  have rp : 0<r := lt_of_lt_of_le (div_pos (by exact_mod_cast Nat.zero_lt_of_lt regular.1.1) sc) box.1
  have lr : ((w.1:ℚ)+width)/scale < r := by linarith only [cv.1,pass.1]
  have cmp : (p.2-radius)*r < 2 := (lt_div_iff₀ rp).mp (by linarith only [pass.2])
  have ur : r < (w.2:ℚ)/scale := by
    by_contra! bad
    exact (not_lt_of_ge (cv.2.2.trans (mul_le_mul_of_nonneg_left bad cv.2.1.le))) cmp
  have wlo := (div_lt_div_iff_of_pos_right sc).mp (lr.trans_le box.2)
  have whi := (div_lt_div_iff_of_pos_right sc).mp (box.1.trans_lt ur)
  have wid : (hi:ℚ)≤(lo:ℚ)+width := by exact_mod_cast regular.2
  apply accepts wm
  · exact_mod_cast (show (w.1:ℚ)≤lo by linarith only [wlo,wid])
  · exact_mod_cast whi.le

def endpoints (v : Mantissa257.Band) : State := ⟨v.lo,v.hi⟩

private theorem projection (v : Mantissa257.Band) :
    endpoints (Mantissa257.step scale v)=advance (endpoints v) := by
  unfold endpoints Mantissa257.step advance
  split <;> rfl

private theorem advance_iter (d : Nat) (v : State) : advance (iter d v)=iter (d+1) v := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => exact ih (advance v)

theorem projected (d : Nat) :
    endpoints (Mantissa257.scan scale d)=iter d ⟨scale,scale⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Mantissa257.scan,projection,ih]
    exact advance_iter d _

theorem calibrated {d : Nat} (reg : regular (iter d ⟨scale,scale⟩)=true) :
    let v := iter d ⟨scale,scale⟩
    (v.lo:ℚ)/scale ≤ ratio d ∧ ratio d ≤ (v.hi:ℚ)/scale := by
  rw [←projected] at reg ⊢
  rw [regular_iff] at reg
  exact Mantissa257.ratio_bounds (by decide) (Mantissa257.scan_contains scale d) reg.1.1.le reg.1.2

end K19Mandatory
