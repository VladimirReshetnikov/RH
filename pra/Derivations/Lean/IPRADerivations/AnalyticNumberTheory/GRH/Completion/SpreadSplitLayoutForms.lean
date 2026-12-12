import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutPrograms

/-! Both tests have the prescribed affine values. The left
functional has an extra nonzero scalar, while the right
functional reads the conjugated dual matrix from the grid. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem form_step (D : PTm 3) (p N s m B z d i k j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) (hk : Γ ⊢[PRAAx] lt k (pw p m)) :
    let w := payload p N s m B z
    let L := formCode D
    Γ ⊢[PRAAx] lhs L p w d (step p m i k j) ≐ rem (lhs L p w d i + lhs L p w d k * j) p := by
  intro w L
  unfold lhs L w
  ipra_rw [form_code,form_code,form_code,layout_pair _ _ _ _ _ _ _ _ _ _ hp hi hk]
    using [subst_tracePair,subst_layout,subst_inst2]
  exact scale_step _ _ _ _ _ hp

theorem probe_step (D : PTm 3) (X : PTm 2) (p N s m B z d g i k j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) (hk : Γ ⊢[PRAAx] lt k (pw p m)) :
    let w := payload p N s m B z
    let A := matrixCode D
    Γ ⊢[PRAAx] rhs A X p N s w d g (step p m i k j) ≐
      rem (rhs A X p N s w d g i + rhs A X p N s w d g k * j) p := by
  intro w A
  let r := groupWord p N s g
  let a := twoSided p N s (reciprocal p N s r) r (inst2 X (quo d (pred p)) w)
  have read (t : PTm n) : Γ ⊢[PRAAx] rhs A X p N s w d g t ≐ tracePair p N s a (layout D p N s t z) :=
    pair_congr p N s (.eqRefl a) (matrix_code D p N s m B z t)
  refine (read _).eqTrans ((layout_pair D p N s m a i k z j hp hi hk).eqTrans ?_)
  exact congrAp2 remF (congrAdd (read i).eqSymm
    ((mul_comm _ _).eqTrans (congrMul (read k).eqSymm (.eqRefl _)))) (.eqRefl _)

theorem layout_linear (D : PTm 3) (X : PTm 2) (p N s m B z d g i k j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) (hk : Γ ⊢[PRAAx] lt k (pw p m)) :
    Γ ⊢[PRAAx] linearAt (matrixCode D) (formCode D) X advance p N s (payload p N s m B z) d g k i j := by
  dsimp only [linearAt]
  have e := advance_at (Γ := Γ) p m (pairT (pairT N s) (pairT B z)) i k j
  ipra_rw [e] using [subst_lhs,subst_rhs,payload]
  exact .andI (form_step _ _ _ _ _ _ _ _ _ _ _ hp hi hk) (probe_step _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi hk)

#print axioms form_step
#print axioms probe_step
#print axioms layout_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
