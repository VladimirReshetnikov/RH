import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealRootProduct

/-! A symmetric four-residue period has entries at x, x+h, y,
y+h. Convexity of the real Dirichlet weights survives the literal
integer rounding with an error of two numerator units per period. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueWeightGap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factors (u v x y a b : PTm n) : Γ ⊢[PRAAx]
    (pw u b*pw x a)*(pw v b*pw y a) ≐ pw (x*y) a*pw (u*v) b := by
  have xy := natEq (pw_mul_bases (Γ := Γ) x y a)
  have uv := natEq (pw_mul_bases (Γ := Γ) u v b)
  apply deriveNat
  ipra_simps
  rw [xy,uv]
  ring

/-- Ordered products of indices give oppositely ordered rounded
weights, with one integer unit on each of the upper factors. -/
theorem product_order (K a b x y u v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] le (x*y) (u*v)) :
    let w := rootWeight K a b
    Γ ⊢[PRAAx] le (w u*w v) (succ (w x)*succ (w y)) := by
  intro w
  let T := pw two (K*b)
  let A := pw (x*y) a
  let B := pw (u*v) a
  let U := pw (w u*w v) b
  let V := pw (succ (w x)*succ (w y)) b
  have low := Common.mul_le_mul (rw_spec_le K a b u hb) (rw_spec_le K a b v hb)
  have high := Common.mul_le_mul (PrincipalRealLeftWeight.next_bound K a b x hx) (PrincipalRealLeftWeight.next_bound K a b y hy)
  have down : Γ ⊢[PRAAx] le (B*U) (T*T) := le_congr (factors _ _ _ _ _ _) (.eqRefl _) low
  have up : Γ ⊢[PRAAx] le (T*T) (A*V) := le_congr (.eqRefl _) (factors _ _ _ _ _ _) high
  have cmp := le_trans (mul_le_mul_right U (pw_le_pw a h)) (le_trans down up)
  exact natural_power_order_reflect _ _ _ hb (mul_le_cancel_at (Common.pos_of_one_le (pw_one_le (positive_product _ _ hx hy) a)) cmp)

/-- The mass of the two middle residues is bounded by the mass
of the outer residues plus two units of the finite weight numerator. -/
theorem two_units (K a b x h y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hx : Γ ⊢[PRAAx] le one x) (hxy : Γ ⊢[PRAAx] le x y) :
    let w := rootWeight K a b
    Γ ⊢[PRAAx] le (w (x+h)+w y) (w x+w (y+h)+two) := by
  intro w
  let A := succ (w x)
  let B := w (x+h)
  let C := w y
  let D := succ (w (y+h))
  let E := monus A C
  have upper := le_trans (le_trans hx hxy) (le_add_right y h)
  have idx : Γ ⊢[PRAAx] le (x*(y+h)) ((x+h)*y) := by ipra_le sl (mul_le_mul_right h hxy)
  have prod : Γ ⊢[PRAAx] le (B*C) (A*D) := product_order K a b x (y+h) (x+h) y hb hx upper idx
  have ba : Γ ⊢[PRAAx] le B A := le_trans (rw_anti K a b (le_add_right x h)) (le_succ_self _)
  have ca : Γ ⊢[PRAAx] le C A := le_trans (rw_anti K a b hxy) (le_succ_self _)
  have e := eq_add_of_le ca
  have base := mul_le_mul_right E ba
  have add := add_le_add_right (B*C+A*C) base
  have l : Γ ⊢[PRAAx] B*E+(B*C+A*C) ≐ A*(B+C) := by
    have k := natEq (congrMul (.eqRefl B) e)
    apply deriveNat
    ipra_simps
    dsimp only [E]
    linear_combination -k
  have r : Γ ⊢[PRAAx] A*E+(B*C+A*C) ≐ A*A+B*C := by
    have k := natEq (congrMul (.eqRefl A) e)
    apply deriveNat
    ipra_simps
    dsimp only [E]
    linear_combination -k
  have hsum := le_trans (le_congr l r add) (add_le_add_left (A*A) prod)
  have total : Γ ⊢[PRAAx] le (A*(B+C)) (A*(w x+w (y+h)+two)) :=
    le_congr (.eqRefl _) (by dsimp only [A,D]; ipra_ring) hsum
  exact mul_le_cancel_at (Common.pos_of_one_le (Common.one_le_succ (w x))) total

/-- In the first period the two positive outer masses have a
strict reserve of one thirty-second of the unit, up to the same
two integer rounding units. -/
theorem first_gap (K a b h y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hh : Γ ⊢[PRAAx] le one h) (hy : Γ ⊢[PRAAx] le two y) :
    let w := rootWeight K a b
    let U := GaussianCoefficientNameBounds.unit K
    Γ ⊢[PRAAx] le (num 32*(w (one+h)+w y)+U) (num 32*(U+w (y+h)+two)) := by
  intro w U
  let A := succ U
  let B := w (one+h)
  let C := w y
  let Z := succ (w (y+h))
  let E := monus A B
  let F := monus A C
  have hU := GaussianCoefficientNameBounds.unit_positive (Γ := Γ) K
  have pos := le_trans Common.one_le_two hy
  have up := le_trans pos (le_add_right y h)
  have idx : Γ ⊢[PRAAx] le (one*(y+h)) ((one+h)*y) := by ipra_le sl (mul_le_mul_right h pos)
  have raw := product_order K a b one (y+h) (one+h) y hb (le_refl one) up idx
  have pr : Γ ⊢[PRAAx] le (B*C) (A*Z) :=
    le_congr (.eqRefl _) (congrMul (congrSucc (rw_one K a b)) (.eqRefl _)) raw
  have eB : Γ ⊢[PRAAx] A ≐ B+E := eq_add_of_le (le_trans (rw_le K a b (one+h)) (le_succ_self U))
  have eC : Γ ⊢[PRAAx] A ≐ C+F := eq_add_of_le (le_trans (rw_le K a b y) (le_succ_self U))
  have cutB := PrincipalRealRootProduct.three_quarters K a b (one+h) hb half
    (show Γ ⊢[PRAAx] le two (one+h) by ipra_le sl hh)
  have cutC := PrincipalRealRootProduct.three_quarters K a b y hb half hy
  have eb : Γ ⊢[PRAAx] le U (num 4*E) := by
    have eq := natEq (show Γ ⊢[PRAAx] succ U ≐ B+E from eB)
    ipra_le sl cutB + 4*sl (zero_le (one : PTm n)) using
      try ipra_simps
      first | linear_combination 4*eq | linear_combination -4*eq
  have ec : Γ ⊢[PRAAx] le U (num 4*F) := by
    have eq := natEq (show Γ ⊢[PRAAx] succ U ≐ C+F from eC)
    ipra_le sl cutC + 4*sl (zero_le (one : PTm n)) using
      try ipra_simps
      first | linear_combination 4*eq | linear_combination -4*eq
  have gain := Common.mul_le_mul eb ec
  have offset : Γ ⊢[PRAAx] A*(B+C)+E*F ≐ A*A+B*C := by
    have pa := natEq (congrMul (.eqRefl A) eB)
    have pc := natEq (congrMul (.eqRefl C) eB)
    have qe := natEq (congrMul (.eqRefl E) eC)
    apply deriveNat
    ipra_simps
    linear_combination -pa+pc-qe
  have sum := le_congr offset.eqSymm (by ipra_ring : Γ ⊢[PRAAx] A*A+A*Z ≐ A*(A+Z))
    (add_le_add_left (A*A) pr)
  have au : Γ ⊢[PRAAx] le A (two*U) := by dsimp only [A]; ipra_le sl hU
  have au' := mul_le_mul_right U au
  have final : Γ ⊢[PRAAx] le (A*(num 32*(B+C)+U)) (A*(num 32*(U+w (y+h)+two))) := by
    dsimp only [A,Z] at *
    ipra_le 32*sl sum + 2*sl gain + sl au'
  exact mul_le_cancel_at (Common.pos_of_one_le (Common.one_le_succ U)) final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueWeightGap
