import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealRootProduct

/-! A symmetric four-residue period has entries at x, x+h, y,
y+h. Convexity of the real Dirichlet weights survives the literal
integer rounding with an error of two numerator units per period. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueWeightGap

open_ipra
open LeanProofs.IPRA.Analysis
open RationalNonnegativePowerOrder (natural_power_order_reflect)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factors (u v x y a b : PTm n) : Γ ⊢[PRAAx]
    (pw u b*pw x a)*(pw v b*pw y a) ≐ pw (x*y) a*pw (u*v) b :=
  (by ipra_ring : Γ ⊢[PRAAx] (pw u b*pw x a)*(pw v b*pw y a) ≐ (pw x a*pw y a)*(pw u b*pw v b)).eqTrans
    (congrMul (pw_mul_bases x y a).eqSymm (pw_mul_bases u v b).eqSymm)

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
  exact natural_power_order_reflect _ _ _ hb
    (mul_le_cancel_at (d := A) (c := pred A) (by ipra_pos [hx, hy] using [A]) cmp)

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
  have prod : Γ ⊢[PRAAx] le (B*C) (A*D) := product_order K a b x (y+h) (x+h) y hb hx
    (by ipra_pos [hx, hxy]) (by ipra_le! with [mul_le_mul_right h hxy])
  have ba : Γ ⊢[PRAAx] le B A := le_trans (rw_anti K a b (le_add_right x h)) (le_succ_self _)
  have e := eq_add_of_le (le_trans (rw_anti K a b hxy) (le_succ_self _) : Γ ⊢[PRAAx] le C A)
  have total : Γ ⊢[PRAAx] le (A*(B+C)) (A*(w x+w (y+h)+two)) := by
    ipra_le! with [mul_le_mul_right E ba, prod, congrMul (.eqRefl B) e, congrMul (.eqRefl A) e] using [A, D]
  exact mul_le_cancel_at (.eqRefl A) total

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
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos
  have raw := product_order K a b one (y+h) (one+h) y hb (le_refl one) (by ipra_pos [hy])
    (by ipra_le! with [mul_le_mul_right h (by ipra_pos [hy] : Γ ⊢[PRAAx] le one y)])
  have pr : Γ ⊢[PRAAx] le (B*C) (A*Z) :=
    le_congr (.eqRefl _) (congrMul (congrSucc (rw_one K a b)) (.eqRefl _)) raw
  have eB : Γ ⊢[PRAAx] A ≐ B+E := eq_add_of_le (le_trans (rw_le K a b (one+h)) (le_succ_self U))
  have eC : Γ ⊢[PRAAx] A ≐ C+F := eq_add_of_le (le_trans (rw_le K a b y) (le_succ_self U))
  have cutB := PrincipalRealRootProduct.three_quarters K a b (one+h) hb half (by ipra_le! with [hh])
  have cutC := PrincipalRealRootProduct.three_quarters K a b y hb half hy
  have eb : Γ ⊢[PRAAx] le U (num 4*E) := by ipra_le! with [cutB, eB] using [A]
  have ec : Γ ⊢[PRAAx] le U (num 4*F) := by ipra_le! with [cutC, eC] using [A]
  have final : Γ ⊢[PRAAx] le (A*(num 32*(B+C)+U)) (A*(num 32*(U+w (y+h)+two))) := by
    ipra_le! with [pr, Common.mul_le_mul eb ec,
      mul_le_mul_right U (by ipra_le! with [hU] using [A] : Γ ⊢[PRAAx] le A (two*U)),
      congrMul (.eqRefl A) eB, congrMul (.eqRefl C) eB, congrMul (.eqRefl E) eC] using [A, Z]
  exact mul_le_cancel_at (.eqRefl A) final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueWeightGap
