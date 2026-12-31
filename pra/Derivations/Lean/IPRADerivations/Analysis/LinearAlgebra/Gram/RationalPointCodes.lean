import IPRADerivations.Core.GuardedEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointExtensionality
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricRows

/-! # One decoder for all finitely supported rational points

A row index pairs the inclusive cutoff with a sequence of local matrices.
Tabulating through the cutoff preserves the extended point everywhere.
An arbitrary row is read by its two projections, with no requirement
that its sequence have a canonical encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def codeIndex : PTm 2 := var 0

def codeRows : PTm 2 := entry (var 1) (var 0)

theorem codeIndex_at (i y : PTm n) : inst2 codeIndex i y = i := by
  simp only [inst2,codeIndex,Syn.subst_var,Matrix.cons_val_zero]

theorem codeRows_at (p t : PTm n) : inst2 codeRows p t = entry t p := by
  simp only [inst2,codeRows,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem code_point_le (i m p : PTm n) (hp : Γ ⊢[PRAAx] le p (fstT i)) :
    Γ ⊢[PRAAx] point codeRows p (fstT i) m (sndT i) ≐ entry (sndT i) p := by
  rw [← codeRows_at]
  exact point_le codeRows _ _ _ _ hp

theorem codeMask_iff (E a C U h : PTm 1) (i y : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (isometricMask codeRows codeIndex E a C U h) i y ≐ zero))
      (isometricPoint codeRows (inst1 E y) (inst1 a y) (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y))
        (inst1 U y) (inst1 h y) (fstT i) (sndT i)) := by
  have f := isometricMask_iff (Γ := Γ) codeRows codeIndex E a C U h i y
  dsimp only at f
  rw [codeIndex_at] at f
  exact f

def pointCode (L : PTm 2) (D t : PTm n) := pairT D (sequence L (succ D) t)

ipra_subst pointCode [subst_pairT,subst_sequence]

theorem pointCode_fst (L : PTm 2) (D t : PTm n) :
    Γ ⊢[PRAAx] fstT (pointCode L D t) ≐ D :=
  fst_pair _ _

theorem pointCode_snd (L : PTm 2) (D t : PTm n) :
    Γ ⊢[PRAAx] sndT (pointCode L D t) ≐ sequence L (succ D) t :=
  snd_pair _ _

theorem pointCode_at (L : PTm 2) (t : PTm n) {p D : PTm n} (hp : Γ ⊢[PRAAx] le p D) :
    Γ ⊢[PRAAx] inst2 codeRows p (sndT (pointCode L D t)) ≐ inst2 L p t := by
  rw [codeRows_at]
  ipra_rw [pointCode_snd] using [subst_entry]
  exact sequence_decode L (Order.lt_succ_of_le hp)

theorem pointCode_point (L : PTm 2) (p m D t : PTm n) :
    Γ ⊢[PRAAx] point L p D m t ≐ point codeRows p (fstT (pointCode L D t)) m (sndT (pointCode L D t)) := by
  ipra_rw [pointCode_fst] using [subst_point]
  ipra_rcases lt_or_le D p as high | low
  · exact (point_gt L _ _ _ _ high).eqTrans (point_gt codeRows _ _ _ _ high).eqSymm
  exact (point_le L _ _ _ _ low).eqTrans
    ((point_le codeRows _ _ _ _ low).eqTrans (pointCode_at L t low)).eqSymm

theorem pointCode_same (L : PTm 2) (m D t : PTm n) :
    Γ ⊢[PRAAx] samePoint L codeRows m D (fstT (pointCode L D t)) t (sndT (pointCode L D t)) := by
  unfold samePoint
  ipra_enter [_hp] using [subst_prime,subst_point,subst_pointCode,subst_fstT,subst_sndT]
  exact pointCode_point L _ _ _ _

theorem pointCode_isometric_iff (L : PTm 2) (E a H U h D t : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (isometricPoint L E a H U h D t)
      (isometricPoint codeRows E a H U h (fstT (pointCode L D t)) (sndT (pointCode L D t))) := by
  ipra_rw [pointCode_fst] using [Fm.iff,subst_isometricPoint]
  unfold isometricPoint
  refine .iffAll (.iffImpUnder (.iffImpUnder ?_))
  ipra_step [low,_hp] using [subst_prime,subst_isometry,subst_inst2,subst_sndT,subst_pointCode]
  ipra_rw [pointCode_at L (Syn.shift t) low] using [Fm.iff,subst_isometry]
  exact .iffRefl _

theorem pointCode_mask_iff (L : PTm 2) (E a C U h : PTm 1) (D t y : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (isometricMask codeRows codeIndex E a C U h) (pointCode L D t) y ≐ zero))
      (isometricPoint L (inst1 E y) (inst1 a y) (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y))
        (inst1 U y) (inst1 h y) D t) :=
  (codeMask_iff E a C U h (pointCode L D t) y).iffTrans
    (pointCode_isometric_iff L _ _ _ _ _ D t).iffSymm

#print axioms codeIndex_at
#print axioms codeRows_at
#print axioms code_point_le
#print axioms codeMask_iff
#print axioms subst_pointCode
#print axioms pointCode_fst
#print axioms pointCode_snd
#print axioms pointCode_at
#print axioms pointCode_point
#print axioms pointCode_same
#print axioms pointCode_isometric_iff
#print axioms pointCode_mask_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
