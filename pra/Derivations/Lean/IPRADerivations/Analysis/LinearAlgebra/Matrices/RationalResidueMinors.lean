import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueExtensions
import IPRADerivations.Combinatorics.WeightedTests.SpreadKernelCover

/-! # Sum the residue estimates over all leading minors

For each failed minor at least q vectors must lie in the left kernel.
The test families give an upper bound for the weighted mass of these
vectors. Charge each minor and apply the cover of the closed set. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations subst_translations)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram (cosets subst_cosets)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (peak subst_peak)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular
  (rank_drop estimates subst_at_vector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget
  (admissible subst_admissible field dimensions)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (small)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (covers)
open LeanProofs.IPRA.Combinatorics.WeightedTests
  (kernelTest kernelTests small_of_kernels subst_kernelTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minor (p f rank a e D X Y K bad : PTm 2) (I G q r u z i t l : PTm n) :=
  rank_drop K bad G (pw q l) q (pairT l t) ⋏
    Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift l)) ⟶
      sample p f rank a e D X Y K (Syn.shift I) (Syn.shift G) (pw (Syn.shift q) (Syn.shift l))
        (pw (Syn.shift q) (Syn.shift r)) (Syn.shift q) (Syn.shift u) (Syn.shift z) (Syn.shift i)
        (pairT (Syn.shift l) (Syn.shift t)) (var 0))

def minors (p f rank a e D X Y K bad : PTm 2) (I G q M r u z i t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ minor p f rank a e D X Y K bad
    (Syn.shift I) (Syn.shift G) (Syn.shift q) (Syn.shift r) (Syn.shift u)
    (Syn.shift z) (Syn.shift i) (Syn.shift t) (var 0))

ipra_subst minor [Syn.subst_shift,Syn.shift_subst]
ipra_subst minors [Syn.subst_shift,Syn.shift_subst]

variable {F w p inv f c rank a e D X Y K bad closed : PTm 2}
  {S m d G J x u y z I b k i q M r t : PTm n}
  (gs : Γ ⊢[PRAAx] symmetric S m) (gp : Γ ⊢[PRAAx] positivePivots S m)
  (hG : Γ ⊢[PRAAx] le one G) (hJ : Γ ⊢[PRAAx] le one J)
  (perm : Γ ⊢[PRAAx] translations p inv G u)
  (kernel : Γ ⊢[PRAAx] gram (relative p w) F S m d G x (pairT u y))
  (labels : Γ ⊢[PRAAx] cosets p f c G J u (pairT i z))
  (sel : Γ ⊢[PRAAx] i ≐ peak w f rank I G b k y z)
  (adm : Γ ⊢[PRAAx] admissible b q k M r)

include gs gp hG hJ perm kernel labels sel adm

theorem minor_bound {l : PTm n} (hl : Γ ⊢[PRAAx] lt l M)
    (h : Γ ⊢[PRAAx] minor p f rank a e D X Y K bad I G q r u z i t l) :
    Γ ⊢[PRAAx] kernelTest (restrict w f) K bad G b q k (pairT y (pairT i z)) t l := by
  refine .andI h.andE₁ ?_
  unfold estimates
  ipra_enter [hj] with [gs,gp,hG,hJ,perm,kernel,labels,sel,adm,hl] using
    [subst_symmetric,subst_positivePivots,subst_translations,subst_gram,subst_cosets,
     subst_peak,subst_admissible,subst_at_vector]
  have dim := dimensions _ _ _ _ _ _ adm hl
  have fieldSize := field _ _ _ _ _ adm
  exact sample_bound gs gp hG dim.andE₁ dim.andE₂.andE₁ perm kernel hJ labels fieldSize.andE₂
    (pw_one_le (le_trans Common.one_le_two fieldSize.andE₂) _) fieldSize.andE₁ sel
    (h.andE₂.allOpen.wk.impE hj)

theorem closed_bound (cover : Γ ⊢[PRAAx] covers bad closed G M t)
    (h : Γ ⊢[PRAAx] minors p f rank a e D X Y K bad I G q M r u z i t) :
    Γ ⊢[PRAAx] small w f closed G b y z i t := by
  refine small_of_kernels (K := K) adm cover ?_
  unfold kernelTests
  ipra_enter [hl] with [gs,gp,hG,hJ,perm,kernel,labels,sel,adm] using
    [subst_symmetric,subst_positivePivots,subst_translations,subst_gram,subst_cosets,
     subst_peak,subst_admissible,subst_kernelTest]
  exact minor_bound gs gp hG hJ perm kernel labels sel adm hl (h.allOpen.wk.impE hl)

#print axioms closed_bound

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
