import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3
import Mathlib.Tactic

namespace H3Mantissa


structure Band where
  lo : ℕ
  hi : ℕ
  shift : ℕ


def contains (scale d : ℕ) (v : Band) : Prop :=
  v.lo * 2^v.shift ≤ 257^d * scale ∧ 257^d * scale ≤ v.hi * 2^v.shift

def step (scale : ℕ) (v : Band) : Band :=
  let k := if v.lo * 257 ≥ 512 * scale then 9 else 8
  ⟨v.lo * 257 / 2^k, v.hi * 257 / 2^k + 1, v.shift + k⟩

theorem step_contains {scale d : ℕ} {v : Band} (h : contains scale d v) :
    contains scale (d+1) (step scale v) := by
  let k := if v.lo * 257 ≥ 512 * scale then 9 else 8
  have pos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  have left := Nat.div_mul_le_self (v.lo*257) (2^k)
  have right := (Nat.lt_mul_div_succ (v.hi*257) pos).le
  change v.lo*257/2^k * 2^(v.shift+k) ≤ 257^(d+1)*scale ∧
    257^(d+1)*scale ≤ (v.hi*257/2^k+1) * 2^(v.shift+k)
  rw [pow_add,pow_succ]
  constructor
  · calc
      _ = (v.lo*257/2^k * 2^k) * 2^v.shift := by ring
      _ ≤ (v.lo*257)*2^v.shift := Nat.mul_le_mul_right _ left
      _ = (v.lo*2^v.shift)*257 := by ring
      _ ≤ (257^d*scale)*257 := Nat.mul_le_mul_right _ h.1
      _ = _ := by ring
  · calc
      _ = (257^d*scale)*257 := by ring
      _ ≤ (v.hi*2^v.shift)*257 := Nat.mul_le_mul_right _ h.2
      _ = (v.hi*257)*2^v.shift := by ring
      _ ≤ (2^k*(v.hi*257/2^k+1))*2^v.shift := Nat.mul_le_mul_right _ right
      _ = _ := by ring




/-- An interval entirely in the normalized range identifies the exact binary shift. -/
theorem log2_of_normalized {s d : ℕ} {v : Band} (hs : 0 < s) (h : contains s d v)
    (hlo : s ≤ v.lo) (hhi : v.hi < 2*s) : (257^d : ℕ).log2 = v.shift := by
  apply (Nat.log2_eq_iff (pow_ne_zero _ (by decide : (257 : ℕ) ≠ 0))).2
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := s) _ hs
    exact (Nat.mul_comm _ s).le.trans ((Nat.mul_le_mul_right _ hlo).trans h.1)
  · apply Nat.lt_of_mul_lt_mul_right (a := s)
    calc
      257^d*s ≤ v.hi*2^v.shift := h.2
      _ < (2*s)*2^v.shift := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2^(v.shift+1)*s := by rw [pow_succ]; ring


def ratio (d : ℕ) : ℚ := ((257^d : ℕ):ℚ)/((2^(Nat.log2 (257^d)) : ℕ):ℚ)

def product (s : ℕ) (x y : Band) : Band :=
  let k : ℕ := if 2*s*s ≤ x.lo*y.lo then 1 else 0
  let den := s*2^k
  ⟨x.lo*y.lo/den,x.hi*y.hi/den+1,x.shift+y.shift+k⟩

theorem product_contains {s a b : ℕ} {x y : Band} (hs : 0<s)
    (hx : contains s a x) (hy : contains s b y) : contains s (a+b) (product s x y) := by
  let k : ℕ := if 2*s*s ≤ x.lo*y.lo then 1 else 0
  let den := s*2^k
  have hd : 0<den := Nat.mul_pos hs (Nat.pow_pos (by decide))
  have lo := Nat.mul_le_mul hx.1 hy.1
  have hi := Nat.mul_le_mul hx.2 hy.2
  have down := Nat.div_mul_le_self (x.lo*y.lo) den
  have up := (Nat.lt_mul_div_succ (x.hi*y.hi) hd).le
  change (x.lo*y.lo/den)*2^(x.shift+y.shift+k) ≤ 257^(a+b)*s ∧
    257^(a+b)*s ≤ (x.hi*y.hi/den+1)*2^(x.shift+y.shift+k)
  simp only [pow_add]
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=s) _ hs
    calc
      _ = (x.lo*y.lo/den*den)*(2^x.shift*2^y.shift) := by dsimp [den]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ down
      _ = (x.lo*2^x.shift)*(y.lo*2^y.shift) := by ring
      _ ≤ _ := lo
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right (c:=s) _ hs
    calc
      _ = (257^a*s)*(257^b*s) := by ring
      _ ≤ _ := hi
      _ = (x.hi*y.hi)*(2^x.shift*2^y.shift) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ up
      _ = _ := by dsimp [den]; ring

theorem ratio_bounds {s d : ℕ} {v : Band} (hs : 0<s) (h : contains s d v)
    (lo : s≤v.lo) (hi : v.hi<2*s) :
    (v.lo:ℚ)/s ≤ ratio d ∧ ratio d ≤ (v.hi:ℚ)/s := by
  unfold ratio
  rw [log2_of_normalized hs h lo hi]
  constructor
  · apply (div_le_div_iff₀ (by exact_mod_cast hs) (by positivity)).2
    exact_mod_cast h.1
  · apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hs)).2
    simpa [mul_comm] using (show ((257^d*s:ℕ):ℚ) ≤ ((v.hi*2^v.shift:ℕ):ℚ) by exact_mod_cast h.2)




def initial (s : ℕ) : Band := ⟨s,s,0⟩
def binaryBand (s : ℕ) : ℕ → ℕ → Band
  | 0, _ => initial s
  | n+1,d =>
    let w := binaryBand s n (d/2)
    let z := product s w w
    if d%2=0 then z else product s z (step s (initial s))

theorem binaryBand_contains {s : ℕ} (hs : 0<s) (n d : ℕ) (hd : d<2^n) :
    contains s d (binaryBand s n d) := by
  have init : contains s 0 (initial s) := by simp [contains,initial]
  induction n generalizing d with
  | zero =>
    have : d=0 := by simpa using hd
    subst d
    exact init
  | succ n ih =>
    rw [pow_succ] at hd
    have half := ih (d/2) (by omega)
    have both := product_contains hs half half
    unfold binaryBand
    split
    next even => simpa only [show d/2+d/2=d by omega] using both
    next odd =>
      simpa only [show d/2+d/2+1=d by omega] using product_contains hs both (step_contains init)

def exactBand (d : ℕ) := binaryBand (2^160) 20 d

theorem exact_ratio {d : ℕ} (hd : d<2^20) (regular : 2^160≤(exactBand d).lo ∧
    (exactBand d).hi<2*2^160) :
    ((exactBand d).lo:ℚ)/(2^160:ℕ)≤ratio d ∧
    ratio d≤((exactBand d).hi:ℚ)/(2^160:ℕ) :=
  ratio_bounds (by positivity) (binaryBand_contains (by positivity) _ _ hd) regular.1 regular.2


end H3Mantissa
namespace K19FineTransport
structure Box where
  raw : Nat
  lo₀ : Nat
  hi₀ : Nat
  lo₁ : Nat
  hi₁ : Nat

abbrev S : Nat := 2^112
abbrev W : Nat := 2^96
abbrev P : Nat := 2^80
def Box.lo (b : Box) (s : Bool) : Nat := if s then b.lo₁ else b.lo₀
def Box.hi (b : Box) (s : Bool) : Nat := if s then b.hi₁ else b.hi₀

def indices : List ℕ := [65739,67036,69686,78904,97999,160155,209759,215528,235566,237183,264910,270244,300477,311705,312069,313803,325146,407535,433777,488928,518130]
def boxAt (d : ℕ) : Box :=
  let r := (H3Mantissa.exactBand d).lo/2^48
  ⟨r,r*W/S-2^16,((r+1)*W+S-1)/S+2^16,
    2*S*W/(r+1)-2^16,(2*S*W+r-1)/r+2^16⟩
def boxes := indices.map fun d => (d,boxAt d)

end K19FineTransport
namespace H3Window
open H3Mantissa K19FineTransport Finset
abbrev tolerance : ℚ := 1/2^80
abbrev windowscale : ℕ := 2^96
def L (d : ℕ) : ℚ := ((H3Mantissa.exactBand d).lo:ℚ)/(2^160:ℕ)
def U (d : ℕ) : ℚ := ((H3Mantissa.exactBand d).hi:ℚ)/(2^160:ℕ)
def good (d : ℕ) (lo hi : Bool→ℕ) : Bool :=
  decide (d<2^20 ∧ 2^160≤(H3Mantissa.exactBand d).lo ∧ (H3Mantissa.exactBand d).hi<2*2^160 ∧
    0<L d ∧ (lo false:ℚ)/windowscale≤L d-tolerance ∧ U d+tolerance≤(hi false:ℚ)/windowscale ∧
    (lo true:ℚ)/windowscale≤2/U d-tolerance ∧ 2/L d+tolerance≤(hi true:ℚ)/windowscale)

theorem widen {d : ℕ} {lo hi : Bool→ℕ} (ok : good d lo hi=true) (s : Bool) :
    (lo s:ℚ)/windowscale ≤ (if s then 2/ratio d else ratio d)-tolerance ∧
    (if s then 2/ratio d else ratio d)+tolerance ≤ (hi s:ℚ)/windowscale := by
  obtain ⟨dd,left,right,pos,l0,h0,l1,h1⟩ := of_decide_eq_true ok
  obtain ⟨low,high⟩ := H3Mantissa.exact_ratio dd ⟨left,right⟩
  change L d≤ratio d at low
  change ratio d≤U d at high
  cases s with
  | false => exact ⟨l0.trans (sub_le_sub low (le_refl tolerance)),(add_le_add high (le_refl tolerance)).trans h0⟩
  | true =>
    have invl : 2/U d≤2/ratio d := div_le_div_of_nonneg_left (by norm_num) (pos.trans_le low) high
    have invh : 2/ratio d≤2/L d := div_le_div_of_nonneg_left (by norm_num) pos low
    exact ⟨l1.trans (sub_le_sub invl (le_refl tolerance)),(add_le_add invh (le_refl tolerance)).trans h1⟩

theorem checked : ∀ z ∈ boxes, good z.1 z.2.lo z.2.hi=true := by decide +kernel
theorem guard {P T : Finset ℕ} {d : ℕ} (hd : d ∈ indices)
    (window : let R := (257:ℚ)^d / 2^(Nat.log2 (257^d))
              let M := ∏ p ∈ T, ((p:ℚ)+1)/(p:ℚ)
              let N := ∏ p ∈ P\T, ((p:ℚ)+1)/(p:ℚ)
              2/R-tolerance<M ∧ M<2/R+tolerance ∧ R-tolerance<N ∧ N<R+tolerance) :
    ∃ b, (d,b) ∈ boxes ∧ ∀ s : Bool,
      (b.lo s:ℚ)/windowscale < ∏ p ∈ (if s then T else P\T), ((p:ℚ)+1)/(p:ℚ) ∧
      (∏ p ∈ (if s then T else P\T), ((p:ℚ)+1)/(p:ℚ)) < (b.hi s:ℚ)/windowscale := by
  have keys : boxes.map Prod.fst = indices := by simp [boxes,List.map_map,Function.comp_def]
  obtain ⟨⟨_,b⟩,hb,rfl⟩ := List.mem_map.mp (keys ▸ hd)
  refine ⟨b,hb,?_⟩
  obtain ⟨mlo,mhi,nlo,nhi⟩ := window
  intro s
  obtain ⟨l,h⟩ := widen (checked _ hb) s
  cases s
  · apply And.intro (l.trans_lt _) (LT.lt.trans_le _ h)
    · simpa only [Bool.false_eq_true,if_false,if_true,ratio,Nat.cast_pow,Nat.cast_ofNat] using nlo
    · simpa only [Bool.false_eq_true,if_false,if_true,ratio,Nat.cast_pow,Nat.cast_ofNat] using nhi
  · apply And.intro (l.trans_lt _) (LT.lt.trans_le _ h)
    · simpa only [Bool.false_eq_true,if_false,if_true,ratio,Nat.cast_pow,Nat.cast_ofNat] using mlo
    · simpa only [Bool.false_eq_true,if_false,if_true,ratio,Nat.cast_pow,Nat.cast_ofNat] using mhi
end H3Window

#print axioms H3Window.guard
