import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitTransport
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentInvariance
import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateTranspose

/-! # Invariance of the pairing under dual transport

Transport the two labels from the identity and the relative group
element to g and h. The equation DᵀE = I on packed vectors makes
this simultaneous transport preserve their pairing modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot subst_dot dot_comm matVec matVec_lt subst_matVec transpose dot_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A B D E : PTm 2} {G q d f u z g h j v : PTm n}

def adjointAt (D E : PTm 2) (q d z g j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶
    matVec (transpose D) (Syn.shift q) (Syn.shift d)
      (valAt E (Syn.shift q) (Syn.shift d) (Syn.shift g) (Syn.shift j) (Syn.shift z) (var 0))
      (pairT (Syn.shift q) (pairT (Syn.shift d) (atRow (Syn.shift g) (Syn.shift j) (Syn.shift z)))) ≐ var 0)

def adjointRow (D E : PTm 2) (q d f z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    adjointAt D E (Syn.shift q) (Syn.shift d) (Syn.shift z) (Syn.shift g) (var 0))

def adjointOn (D E : PTm 2) (G q d f z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    adjointRow D E (Syn.shift q) (Syn.shift d) (Syn.shift f) (Syn.shift z) (var 0))

ipra_subst adjointAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst adjointRow [Syn.shift_subst,Syn.subst_shift]
ipra_subst adjointOn [Syn.shift_subst,Syn.subst_shift]

theorem adjointOn_at (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] matVec (transpose D) q d (valAt E q d g j z v)
      (pairT q (pairT d (atRow g j z))) ≐ v := by
  have row : Γ ⊢[PRAAx] adjointRow D E q d f z g := by
    ipra_elim adj at g with [hg] using [adjointOn,subst_adjointRow]
  have place : Γ ⊢[PRAAx] adjointAt D E q d z g j := by
    ipra_elim row at j with [hj] using [adjointRow,subst_adjointAt]
  ipra_elim place at v with [hv] using [adjointAt,subst_matVec,subst_valAt,subst_pairT,subst_atRow]

theorem preserves_pairing (x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] rem (dot q d (valAt D q d g j z x) (valAt E q d g j z v)) q ≐
      rem (dot q d x v) q := by
  refine (congrAp2 remF (dot_comm _ _ _ _) (.eqRefl q)).eqTrans ?_
  refine (dot_transpose D d (valAt E q d g j z v) x (atRow g j z) hq).eqTrans ?_
  ipra_rw [adjointOn_at adj hg hj hv] using [subst_dot]

theorem invariant_of_transports (hq : Γ ⊢[PRAAx] le one q)
    (trA : Γ ⊢[PRAAx] transports p A D G q d f u z)
    (trB : Γ ⊢[PRAAx] transports p B E G q d f u z)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] invariant p A B G q d u j z := by
  unfold invariant invariantAt relative relativeRow
  ipra_enter [hx,hy,hg,hh] with [hq,trA,trB,adj,hj] using
    [subst_transports,subst_adjointOn,subst_value,subst_inst2]
  have left := (transports_at trA hg hh hj hx).andE₂
  have right := (transports_at trB hg hh hj hy).andE₁
  unfold value
  ipra_rw [left.eqSymm,right.eqSymm] using [subst_dot]
  exact (preserves_pairing _ hq adj hg hj (matVec_lt _ _ _ _ hq)).eqSymm

#print axioms preserves_pairing
#print axioms invariant_of_transports

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
