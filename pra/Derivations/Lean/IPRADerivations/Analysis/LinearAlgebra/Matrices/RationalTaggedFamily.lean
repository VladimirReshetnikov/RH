import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicFamily

/-! # Commutation of a finite family by its local squares

The list of small matrices and the destination tags suffice to check
commutation. Each pair of distinct generators is tested once. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (commuting centralizes subst_commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T a V m N f i : PTm n}

def taggedFamily (T a V m N f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    taggedAction (entry (Syn.shift T) (var 0)) (entry (Syn.shift a) (var 0))
      (entry (Syn.shift V) (var 0)) (Syn.shift m) (Syn.shift N))

def squaresAt (a V m N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    taggedSquare (entry (Syn.shift a) (Syn.shift i)) (entry (Syn.shift V) (Syn.shift i))
      (entry (Syn.shift a) (var 0)) (entry (Syn.shift V) (var 0)) (Syn.shift m) (Syn.shift N))

def squares (a V m N f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    squaresAt (Syn.shift a) (Syn.shift V) (Syn.shift m) (Syn.shift N) (var 0))

ipra_subst taggedFamily [Syn.shift_subst,Syn.subst_shift,subst_taggedAction,subst_entry]
ipra_subst squaresAt [Syn.shift_subst,Syn.subst_shift,subst_taggedSquare,subst_entry]
ipra_subst squares [Syn.shift_subst,Syn.subst_shift,subst_squaresAt]

theorem tagged_family_at (h : Γ ⊢[PRAAx] taggedFamily T a V m N f) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] taggedAction (entry T i) (entry a i) (entry V i) m N := by
  ipra_elim h at i with [hi] using [taggedFamily,subst_taggedAction,subst_entry]

theorem squares_at {j : PTm n} (h : Γ ⊢[PRAAx] squares a V m N f)
    (hi : Γ ⊢[PRAAx] lt i f) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] taggedSquare (entry a i) (entry V i) (entry a j) (entry V j) m N := by
  ipra_specialize h at i as row with [hi] using [squares,subst_squaresAt]
  ipra_elim row at j with [hj] using [squaresAt,subst_taggedSquare,subst_entry]

theorem commuting_of_squares (h : Γ ⊢[PRAAx] taggedFamily T a V m N f)
    (g : Γ ⊢[PRAAx] squares a V m N f) :
    Γ ⊢[PRAAx] commuting T (N*m) f := by
  unfold commuting centralizes
  ipra_enter [hi,hj] with [h,g] using [subst_taggedFamily,subst_squares,subst_commutes,subst_entry]
  exact tagged_commutes (tagged_family_at h hi)
    (tagged_family_at h (lt_of_lt_of_le hj (le_of_lt hi))) (squares_at g hi hj)

#print axioms commuting_of_squares

end LeanProofs.IPRA.Analysis.RationalBlockProjection
