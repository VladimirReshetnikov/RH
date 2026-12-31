import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrincipalDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowStabilizer

/-! # A finite list of row conditions on local changes

Each entry gives a prime p, a row count r and an r by m matrix J.
The transition must fix J on the right modulo p. Entries at
nonprimes impose no condition, so that lists can be padded. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (fixesRows subst_fixesRows fixesRows_principal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowMarks (L V : PTm 2) (m D z γ t u : PTm n) :=
  let s := fun a : PTm n => Syn.shift a
  let y := inst2 V (var 0) (sndT (s z))
  let p := fstT y
  Fm.all (lt (var 0) (fstT (s z)) ⟶ prime p ⟶
    fixesRows p one (sndT (sndT y)) (fstT (sndT y))
      (changeAt L p (s m) (s D) (s γ) (s t) (s u)) (s m))

def marksAtLevel (V : PTm 2) (m K z : PTm n) :=
  let s := fun a : PTm n => Syn.shift a
  let y := inst2 V (var 0) (sndT (s z))
  let p := fstT y
  Fm.all (lt (var 0) (fstT (s z)) ⟶ prime p ⟶
    dvd p (s K) ⋏ integralRect p (sndT (sndT y)) (fstT (sndT y)) (s m))

ipra_subst rowMarks [subst_prime,subst_inst2,subst_fixesRows,subst_changeAt]
ipra_subst marksAtLevel [subst_prime,subst_inst2,subst_integralRect]

variable {L V : PTm 2} {m D K z γ t u i : PTm n}

theorem row_mark_at (h : Γ ⊢[PRAAx] rowMarks L V m D z γ t u) (hi : Γ ⊢[PRAAx] lt i (fstT z))
    (hp : Γ ⊢[PRAAx] prime (fstT (inst2 V i (sndT z)))) :
    let y := inst2 V i (sndT z)
    Γ ⊢[PRAAx] fixesRows (fstT y) one (sndT (sndT y)) (fstT (sndT y))
      (changeAt L (fstT y) m D γ t u) m := by
  ipra_elim h at i with [hi,hp] using [rowMarks,subst_prime,subst_inst2,subst_fixesRows,subst_changeAt]

theorem mark_level_at (h : Γ ⊢[PRAAx] marksAtLevel V m K z) (hi : Γ ⊢[PRAAx] lt i (fstT z))
    (hp : Γ ⊢[PRAAx] prime (fstT (inst2 V i (sndT z)))) :
    let y := inst2 V i (sndT z)
    Γ ⊢[PRAAx] dvd (fstT y) K ⋏ integralRect (fstT y) (sndT (sndT y)) (fstT (sndT y)) m := by
  ipra_elim h at i with [hi,hp] using [marksAtLevel,subst_prime,subst_inst2,subst_integralRect]

theorem marks_of_principal (mk : Γ ⊢[PRAAx] marksAtLevel V m K z) (hk : Γ ⊢[PRAAx] le one K)
    (c : Γ ⊢[PRAAx] principalChange L m D K γ t u) :
    Γ ⊢[PRAAx] rowMarks L V m D z γ t u := by
  unfold rowMarks
  ipra_enter [hi,hp] with [mk,hk,c] using [subst_marksAtLevel,subst_principalChange,subst_prime,
    subst_inst2,subst_fixesRows,subst_changeAt]
  have a := mark_level_at mk hi hp
  exact fixesRows_principal hp a.andE₂ (principal_change_one c hp hk a.andE₁)

#print axioms row_mark_at
#print axioms mark_level_at
#print axioms marks_of_principal

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
