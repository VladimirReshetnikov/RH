import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiIncrement

/-! # Three real Gram coordinates of a pair of Gaussian columns

Compute the two new diagonal entries and the real part of the mixed
entry after a real rotation. These relations are additive across rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianRationalMetric (qnormSq)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply negative)
open RationalDivision (subtract)
open RationalGaussianEmbedding (scalarZero)
open RationalJacobi (firstDiag secondDiag pivot twice subst_firstDiag subst_secondDiag subst_pivot)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {c s a b p A B P x y z X Y Z : PTm n}

def realPair (u v : PTm n) :=
  add (multiply (fstT u) (fstT v)) (multiply (sndT u) (sndT v))

def mix (c s u v : PTm n) :=
  pairT (add (multiply c (fstT u)) (multiply s (fstT v)))
    (add (multiply c (sndT u)) (multiply s (sndT v)))

def blockEq (c s a b p A B P : PTm n) :=
  rationalEq A (firstDiag a b p c s) ⋏
  rationalEq B (secondDiag a b p c s) ⋏
  rationalEq P (pivot (subtract a b) p c s)

ipra_subst realPair
ipra_subst mix
ipra_subst blockEq [subst_rationalEq,subst_firstDiag,subst_secondDiag,subst_pivot]

theorem mix_real (c s u v : PTm n) :
    value Γ (fstT (mix c s u v)) = value Γ c * value Γ (fstT u) + value Γ s * value Γ (fstT v) :=
  exactEq (fst_pair _ _)

theorem mix_imag (c s u v : PTm n) :
    value Γ (sndT (mix c s u v)) = value Γ c * value Γ (sndT u) + value Γ s * value Γ (sndT v) :=
  exactEq (snd_pair _ _)

theorem block_entry (c s u v : PTm n) :
    let U := mix c s u v
    let V := mix (negative s) c u v
    Γ ⊢[PRAAx] blockEq c s (qnormSq u) (qnormSq v) (realPair u v)
      (qnormSq U) (qnormSq V) (realPair U V) := by
  dsimp only [blockEq]
  refine .andI (derive ?_) (.andI (derive ?_) (derive ?_))
  all_goals
    ipra_scalar_norm [qnormSq,realPair,firstDiag,secondDiag,pivot,RationalJacobi.sq,twice,mix_real,mix_imag]
    ring

theorem block_zero (c s : PTm n) :
    Γ ⊢[PRAAx] blockEq c s scalarZero scalarZero scalarZero scalarZero scalarZero scalarZero := by
  refine .andI (derive ?_) (.andI (derive ?_) (derive ?_))
  all_goals
    ipra_scalar_norm [firstDiag,secondDiag,pivot,RationalJacobi.sq,twice]
    ring

theorem block_add (h : Γ ⊢[PRAAx] blockEq c s a b p A B P)
    (e : Γ ⊢[PRAAx] blockEq c s x y z X Y Z) :
    Γ ⊢[PRAAx] blockEq c s (add a x) (add b y) (add p z) (add A X) (add B Y) (add P Z) := by
  refine .andI (derive ?_) (.andI (derive ?_) (derive ?_))
  · rw [value_add, sound h.andE₁, sound e.andE₁]
    ipra_scalar_norm [firstDiag,twice]
    ring
  · rw [value_add, sound h.andE₂.andE₁, sound e.andE₂.andE₁]
    ipra_scalar_norm [secondDiag,twice]
    ring
  · rw [value_add, sound h.andE₂.andE₂, sound e.andE₂.andE₂]
    ipra_scalar_norm [pivot]
    ring

#print axioms subst_realPair
#print axioms subst_mix
#print axioms subst_blockEq
#print axioms mix_real
#print axioms mix_imag
#print axioms block_entry
#print axioms block_zero
#print axioms block_add

end LeanProofs.IPRA.Analysis.GaussianJacobi
