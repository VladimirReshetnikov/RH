import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelRestriction

/-! # Residue credit comparison after restricting to a coset stabilizer -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram (cosets)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (credits debits data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_symmetry {K W : PTm 3} {V : ZB3} {F : PTm 2} {G m d N x y J z v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m d N x y)
    (f : Γ ⊢[PRAAx] factor W K V N J z y v) :
    Γ ⊢[PRAAx] symmetricEntries W N z := by
  unfold symmetricEntries symmetricRow
  ipra_enter [hi,hj] with [gs,gp,h,f] using [subst_symmetric,subst_positivePivots,subst_gram,subst_factor]
  exact factor_symmetric gs gp h f hi hj

theorem factored_positive (R : PTm n) {F w p inv D X Y : PTm 2} {K : PTm 3} {V : ZB3}
    {H m d G N q x u y r J z v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric H m) (gp : Γ ⊢[PRAAx] positivePivots H m)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q) (hJ : Γ ⊢[PRAAx] le one J)
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (h : Γ ⊢[PRAAx] gram K F H m d G x z)
    (f : Γ ⊢[PRAAx] factor (relative p w) K V G J (pairT u y) z v)
    (a : Γ ⊢[PRAAx] conditions p D X Y G N q u r) :
    let t := data N q R y r
    let b := ap2 (sumF (debits w D X Y)) G t
    Γ ⊢[PRAAx] le (b+b) (ap2 (sumF (credits w X Y)) G t) := by
  have e := residue_pairing_of_symmetry R hq (factor_symmetry gs gp h f) a
  exact relative_tests gs gp hG perm h (tensor_tests hJ f e)

theorem restricted_positive (R : PTm n) {F w f c p inv D X Y : PTm 2}
    {H m d G N q x u y r J v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric H m) (gp : Γ ⊢[PRAAx] positivePivots H m)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q) (hJ : Γ ⊢[PRAAx] le one J)
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (h : Γ ⊢[PRAAx] gram (relative p w) F H m d G x (pairT u y))
    (labels : Γ ⊢[PRAAx] cosets p f c G J u v)
    (a : Γ ⊢[PRAAx] conditions p D X Y G N q u r) :
    let t := data N q R (pairT y v) r
    let b := ap2 (sumF (debits (restrict w f) D X Y)) G t
    Γ ⊢[PRAAx] le (b+b) (ap2 (sumF (credits (restrict w f) X Y)) G t) :=
  factored_positive R gs gp hG hq hJ perm h (coset_factor w y labels) a

#print axioms restricted_positive

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
