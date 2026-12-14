import IPRADerivations.Algebra.DividedPowers.TableProduct

/-! # Raw divided-power rows of the Gaussian correction

Compute successive pairs of derivatives at zero by primitive recursion.
The update Gᵢ₊₂ = −(i+1)eGᵢ uses no division, so it also works in
characteristic two. The parameter e can be any coefficient code. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def gaussianStart : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  pairT (coeffUnit (fstT a) (sndT a) (fstT b) (sndT b)) (coeffZero (fstT a) (sndT a))

private def gaussianStep : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let e := fstT (sndT (var 2))
  let q := fstT a
  let F := sndT a
  let v := coeffMul q F (fstT b) (sndT b) e (fstT (var 1))
  pairT (sndT (var 1)) (coeffScale q F (pred q) (coeffScale q F (succ (var 0)) v))

private def gaussianPair (q F R S e i : PTm n) :=
  ap2 (rec2 gaussianStart gaussianStep) i (productData q F R S e zero)
omit [Coefficients] in
ipra_subst gaussianPair [subst_ap2,subst_productData]

private theorem pair_zero (q F R S e : PTm n) :
    Γ ⊢[PRAAx] gaussianPair q F R S e zero ≐ pairT (coeffUnit q F R S) (coeffZero q F) := by
  refine (rec2_zero gaussianStart gaussianStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 gaussianStart (productData q F R S e zero) ≐ _
  ipra_eval [inst1,gaussianStart,productData,subst_coeffUnit,subst_coeffZero]

private theorem pair_step (q F R S e i : PTm n) :
    let P := gaussianPair q F R S e i
    Γ ⊢[PRAAx] gaussianPair q F R S e (succ i) ≐ pairT (sndT P)
      (coeffScale q F (pred q) (coeffScale q F (succ i) (coeffMul q F R S e (fstT P)))) := by
  dsimp only
  refine (rec2_succ gaussianStart gaussianStep i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 gaussianStep i (gaussianPair q F R S e i) (productData q F R S e zero) ≐ _
  ipra_eval [gaussianStep,productData,subst_coeffScale,subst_coeffMul]

def gaussianRow (q F R S e i : PTm n) := fstT (gaussianPair q F R S e i)
omit [Coefficients] in
ipra_subst gaussianRow [subst_gaussianPair]

theorem gaussian_row_zero (q F R S e : PTm n) :
    Γ ⊢[PRAAx] gaussianRow q F R S e zero ≐ coeffUnit q F R S :=
  (congrFst (pair_zero _ _ _ _ _)).eqTrans (fst_pair _ _)

theorem gaussian_row_one (q F R S e : PTm n) :
    Γ ⊢[PRAAx] gaussianRow q F R S e one ≐ coeffZero q F :=
  (congrFst (pair_step _ _ _ _ _ zero)).eqTrans ((fst_pair _ _).eqTrans
    ((congrSnd (pair_zero _ _ _ _ _)).eqTrans (snd_pair _ _)))

theorem gaussian_row_step (q F R S e i : PTm n) :
    Γ ⊢[PRAAx] gaussianRow q F R S e (succ (succ i)) ≐
      coeffScale q F (pred q) (coeffScale q F (succ i)
        (coeffMul q F R S e (gaussianRow q F R S e i))) :=
  (congrFst (pair_step _ _ _ _ _ (succ i))).eqTrans ((fst_pair _ _).eqTrans
    ((congrSnd (pair_step _ _ _ _ _ i)).eqTrans (snd_pair _ _)))

private def rowBody : PTm 2 :=
  fstT (ap2 (rec2 gaussianStart gaussianStep) (var 0) (var 1))

/-- The first N raw derivatives at zero of exp(−e t²/2). -/
def gaussian (q F R S N e : PTm n) :=
  sequence rowBody N (productData q F R S e zero)
omit [Coefficients] in
ipra_subst gaussian [subst_sequence,subst_productData]

theorem gaussian_at (q F R S N e i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (gaussian q F R S N e) i ≐ gaussianRow q F R S e i := by
  refine (sequence_decode rowBody hi).eqTrans ?_
  ipra_eval [rowBody,gaussianRow,gaussianPair,subst_ap2]

theorem gaussian_initial (q F R S N e : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (gaussian q F R S N e) zero ≐ coeffUnit q F R S :=
  (gaussian_at _ _ _ _ _ _ _ hN).eqTrans (gaussian_row_zero _ _ _ _ _)

#print axioms gaussian_row_zero
#print axioms gaussian_row_one
#print axioms gaussian_row_step
#print axioms gaussian_at
#print axioms gaussian_initial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
