import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMass


/-! For a pair of test vectors, charge the total mass on either
axis. Only the complement of the axes requires stabilizer bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes

open_ipra
open SpreadResidueOrbit (hits vanishes_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def query (y v z : PTm n) := pairT y (pairT v z)

def limit (q T A y v : PTm n) :=
  T+pred q*(eqb zero y*T+eqb zero v*T+A)

ipra_subst query
ipra_subst limit

theorem trivial_bound (w D X Y : PTm 2) (G u z : PTm n) :
    Γ ⊢[PRAAx] le (hits w D X Y G u z) (ap2 (sumF w) G u) := by
  unfold hits
  ipra_sum_lin on G [_hs]
  ipra_rw [vanishes_at w D X Y _ _ _] using [SpreadResidueOrbit.subst_evaluate]
  exact le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _))

private theorem axis (q Z T A y v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (z : Γ ⊢[PRAAx] le Z T) (e : Γ ⊢[PRAAx] le one (eqb zero y+eqb zero v)) :
    Γ ⊢[PRAAx] le (q*Z) (limit q T A y v) := by
  have h := (Common.pos_of_one_le hq).eqTrans (succ_eq_add_one _)
  unfold limit
  refine le_congr (congrMul h.eqSymm (.eqRefl _)) (.eqRefl _) ?_
  ipra_le (𝔞 (pred q)+1)*sl z + 𝔞 (pred q)*(𝔞 T*sl e + 𝔞 A)

theorem axes (w D X Y : PTm 2) (G q u z A y v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] neg (zero ≐ y) ⟶ neg (zero ≐ v) ⟶
      le (q*hits w D X Y G u (query y v z)) (ap2 (sumF w) G u+pred q*A)) :
    Γ ⊢[PRAAx] le (q*hits w D X Y G u (query y v z)) (limit q (ap2 (sumF w) G u) A y v) := by
  have t := trivial_bound (Γ := Γ) w D X Y G u (query y v z)
  refine .orE (eq_or_ne zero y) ?_ ?_
  · have e : (zero ≐ y) :: Γ ⊢[PRAAx] zero ≐ y := .hyp0
    exact axis _ _ _ _ _ _ hq.wk t.wk (by ipra_rw [eqb_of_eq e]; ipra_le!)
  have hy : neg (zero ≐ y) :: Γ ⊢[PRAAx] neg (zero ≐ y) := .hyp0
  refine .orE (eq_or_ne zero v) ?_ ?_
  · have e : (zero ≐ v) :: neg (zero ≐ y) :: Γ ⊢[PRAAx] zero ≐ v := .hyp0
    exact axis _ _ _ _ _ _ hq.wk.wk t.wk.wk (by ipra_rw [eqb_of_eq e]; ipra_le!)
  have hv : neg (zero ≐ v) :: neg (zero ≐ y) :: Γ ⊢[PRAAx] neg (zero ≐ v) := .hyp0
  have r := (a.wk.wk.impE hy.wk).impE hv
  refine le_trans r ?_
  unfold limit
  ipra_le!

#print axioms axes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes
