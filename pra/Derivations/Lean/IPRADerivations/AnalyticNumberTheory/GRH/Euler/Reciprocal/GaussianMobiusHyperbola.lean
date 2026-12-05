import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianDirichletHyperbola

/-! Regroup each sign of the finite Gaussian Möbius convolution as a
hyperbolic product. Both factors read the same retained row throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianMobiusHyperbola

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open GaussianRationalHorner (qmul qzero subst_qmul canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qzero_canonical)
open GaussianReciprocalHorner (qmul_associative)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianMobiusReciprocal (part mask_at factor pairBody pairTerm pair_body_at convolution)
open RetainedGaussianDirichletHyperbola (cell cellBody cell_body_at factorBody positive_divisor_row_of_zero_first
  divisor_convolution_as_hyperbola)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_part {k : ℕ} (σ : Fin n → PTm k) (pos : Bool) (B d : PTm n) :
    Syn.subst σ (part pos B d) = part pos (Syn.subst σ B) (Syn.subst σ d) := by
  cases pos <;> simp [part,Mobius.muP,Mobius.muN,Mobius.sq,Mobius.om,one,two]

private theorem part_congr {pos : Bool} {B B' d d' : PTm n}
    (hb : Γ ⊢[PRAAx] B ≐ B') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] part pos B d ≐ part pos B' d' := by
  ipra_congr (part pos (var 0) (var 1) : PTm 2) with [hb,hd]

/-- The Möbius-weighted and unweighted row both read the fixed data in
the second projection. The first projection stores the factorization cutoff. -/
def weighted (pos : Bool) (w : PTm 2) : PTm 2 :=
  qmul (radiusPoint (part pos (fstT (var 1)) (var 0)) one) (inst2 w (var 0) (sndT (var 1)))

def plain (w : PTm 2) : PTm 2 := inst2 w (var 0) (sndT (var 1))

theorem weighted_at (pos : Bool) (w : PTm 2) (B x d : PTm n) :
    Γ ⊢[PRAAx] inst2 (weighted pos w) d (pairT B x) ≐
      qmul (radiusPoint (part pos B d) one) (inst2 w d x) := by
  change Γ ⊢[PRAAx] Syn.subst ![d,pairT B x] (weighted pos w) ≐ _
  simp only [weighted,subst_qmul,subst_radiusPoint,subst_part,subst_inst2,subst_sndT,subst_fstT,one,
    PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  exact qmul_congr (radius_congr (part_congr (fst_pair B x) (.eqRefl _)) (.eqRefl _))
    (congrInst2 w (.eqRefl _) (snd_pair B x))

theorem plain_at (w : PTm 2) (B x d : PTm n) :
    Γ ⊢[PRAAx] inst2 (plain w) d (pairT B x) ≐ inst2 w d x := by
  change Γ ⊢[PRAAx] Syn.subst ![d,pairT B x] (plain w) ≐ _
  simp only [plain,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  exact congrInst2 w (.eqRefl _) (snd_pair B x)

private theorem zero_term (pos : Bool) (w : PTm 2) (x B m : PTm n) :
    Γ ⊢[PRAAx] pairTerm pos w x B m zero ≐ qzero := by
  have z := (mask_at (Γ := Γ) pos B m zero).eqTrans (mul_eq_zero_of_left (mul_eq_zero_of_left sg_zero))
  have f := (radius_congr z (.eqRefl one)).eqTrans (canonical_unique _ _ (radiusNumerator zero) one
    (ofGaussian_canonical _ _ (le_refl one)) qzero_canonical (le_refl one)
    (radius_represents zero one (le_refl one)) (zero_represents one))
  exact (qmul_congr f (.eqRefl _)).eqTrans (qmul_zero_left _)

private theorem positive_cell (pos : Bool) (w : PTm 2) (x B m j : PTm n) :
    Γ ⊢[PRAAx] pairTerm pos w x B m (succ j) ≐ cell (weighted pos w) (plain w) m (succ j) (pairT B x) := by
  let d := succ j
  let k := part pos B d
  let e := eqb (rem m d) zero
  let c := radiusPoint e one
  let μ := radiusPoint k one
  let A := inst2 w d x
  let M := quo m d
  let Z := inst2 w M x
  have natMask := (mask_at (Γ := Γ) pos B m d).eqTrans
    (congrMul ((congrMul (sg_succ j) (.eqRefl e)).eqTrans (one_mul e)) (.eqRefl k))
  have scale : Γ ⊢[PRAAx] factor pos B m d ≐ qmul c μ :=
    (radius_congr natMask (one_mul one).eqSymm).eqTrans (radius_multiply e one k one (le_refl one) (le_refl one)).eqSymm
  have first : Γ ⊢[PRAAx] pairTerm pos w x B m d ≐ qmul c (qmul μ (qmul A Z)) :=
    (qmul_congr scale (.eqRefl (qmul A Z))).eqTrans (qmul_associative c μ (qmul A Z))
  have second := qmul_congr (.eqRefl c) (qmul_associative (Γ := Γ) μ A Z).eqSymm
  exact first.eqTrans (second.eqTrans (qmul_congr (.eqRefl c)
    (qmul_congr (weighted_at pos w B x d).eqSymm (plain_at w B x M).eqSymm)))

private theorem positive_row (pos : Bool) (w : PTm 2) (x B i : PTm n) :
    Γ ⊢[PRAAx] convolution pos w x B (succ i) (succ (succ i)) ≐
      GaussianRationalFubini.row (cellBody (weighted pos w) (plain w)) i (succ i) (pairT B x) := by
  let m := succ i
  refine positive_divisor_row_of_zero_first (weighted pos w) (plain w) (pairBody pos w) i
    (pairT B x) (pairT x (pairT B m)) ((pair_body_at pos w x B m zero).eqTrans (zero_term pos w x B m)) ?_
  refine .allI (.impI ?_)
  simp only [m,Syn.shift,subst_pairT,PTm.subst_succ]
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (sh i)) :: Γ.map Fm.shift
  rw [cell_body_at]
  exact (pair_body_at (Γ := Δ) pos w (sh x) (sh B) (succ (sh i)) (succ j)).eqTrans
    (positive_cell pos w (sh x) (sh B) (succ (sh i)) j)

@[simp] private theorem subst_convolution {k : ℕ} (σ : Fin n → PTm k) (pos : Bool) (w : PTm 2) (x B m K : PTm n) :
    Syn.subst σ (convolution pos w x B m K) =
      convolution pos w (Syn.subst σ x) (Syn.subst σ B) (Syn.subst σ m) (Syn.subst σ K) := by
  simp only [convolution,GaussianRationalFiniteSum.subst_sum,subst_pairT]

def coefficientBody (pos : Bool) (w : PTm 2) : PTm 2 :=
  convolution pos w (sndT (var 1)) (fstT (var 1)) (succ (var 0)) (succ (succ (var 0)))

theorem coefficient_body_at (pos : Bool) (w : PTm 2) (x B i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficientBody pos w) i (pairT B x) ≐ convolution pos w x B (succ i) (succ (succ i)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT B x] (coefficientBody pos w) ≐ _
  simp only [coefficientBody,subst_convolution,subst_sndT,subst_fstT,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]
  ipra_congr (convolution pos w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [snd_pair B x,fst_pair B x,.eqRefl (succ i),.eqRefl (succ (succ i))]

/-- Summing the positive or negative literal Möbius divisor coefficients
through X equals the product over the positive factor pairs d*k ≤ X. -/
theorem convolution_as_hyperbola (pos : Bool) (w : PTm 2) (x B X : PTm n) :
    Γ ⊢[PRAAx] sum (coefficientBody pos w) X (pairT B x) ≐
      sum (factorBody (weighted pos w) (plain w)) X (pairT X (pairT B x)) := by
  refine divisor_convolution_as_hyperbola (weighted pos w) (plain w) (coefficientBody pos w) X (pairT B x) (.allI (.impI ?_))
  simp only [Syn.shift,subst_pairT]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  exact (positive_row (Γ := Δ) pos w (sh x) (sh B) i).eqSymm.eqTrans
    (coefficient_body_at pos w (sh x) (sh B) i).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianMobiusHyperbola
