import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityOrdinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityInject

/-! The two explicit index maps between the masked centered samples and the parity rectangle, with an out-of-range sentinel. -/

set_option autoImplicit false
set_option maxHeartbeats 139000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRoute

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalVacuumJacobiSigmaParityInterleave (tag subst_tag bit_bound interleave inst_congr)
open TerminalVacuumJacobiSigmaParityInverse (bit)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open TerminalVacuumJacobiSigmaParityInverse (first second branch)
open TerminalVacuumJacobiSigmaParityRank (subst_rank)
open TerminalVacuumJacobiSigmaParityRadius (subst_first subst_second)
open TerminalVacuumJacobiSigmaParityMask (excess subst_excess fits)
open TerminalVacuumJacobiSigmaParityOrdinal (source target lengthIn lengthOut source_bound target_bound
  subst_source subst_target subst_lengthIn subst_lengthOut)
open TerminalVacuumJacobiSigmaParityDecode (number side subst_number subst_side)
open TerminalVacuumJacobiSigmaParitySource (site retained)
open TerminalVacuumJacobiSigmaParityTarget (hit rowIndex colIndex)
open TerminalVacuumJacobiIndex (mode subst_mode)
local notation "idx" => TerminalVacuumJacobiSigmaParityRank.rank

variable {n : ℕ} {Γ : List (Fm PTm n)}

def route (L : PTm n) (x y : ZT n) :=
  TerminalVacuumJacobiSigmaParityInterleave.select (sg (excess L x y))
    (target L (idx L (first x y)) (idx L (second x y)) (branch x y)) (lengthOut L)

def send (left right : Bool) (N L j k : PTm n) (b s : ZT n) :=
  route L (mode left N b j) (mode right N s k)

def receive (odd : Bool) (N L H t u : PTm n) (b s : ZT n) :=
  let x := rowIndex L t u
  let y := colIndex odd L t u
  source H (number N b x) (number N s y) (side N b x) (side N s y)

ipra_subst branch [subst_remainder,ZT.subst_add,ZT.subst_ofNat]
ipra_subst route [TerminalVacuumJacobiSigmaParityInterleave.subst_select,sg,subst_excess,
  subst_rank,subst_first,subst_second,subst_target,subst_lengthOut]
ipra_subst send [subst_mode]
@[simp] theorem subst_rowIndex {m : ℕ} (σ : Fin n → PTm m) (L t u : PTm n) :
    (rowIndex L t u).subst σ = rowIndex (Syn.subst σ L) (Syn.subst σ t) (Syn.subst σ u) := by
  simp only [rowIndex,ZT.subst_add]
  rfl

@[simp] theorem subst_colIndex {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) (L t u : PTm n) :
    (colIndex odd L t u).subst σ = colIndex odd (Syn.subst σ L) (Syn.subst σ t) (Syn.subst σ u) := by
  cases odd <;> simp only [colIndex,TerminalVacuumJacobiSigmaParityIndex.column,Bool.false_eq_true,
    if_false,if_true,ZT.subst_sub,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero] <;> rfl

ipra_subst receive [subst_source,subst_number,subst_side,subst_rowIndex,subst_colIndex]

theorem drop_index (L : PTm n) (x y : ZT n)
    (off : Γ ⊢[PRAAx] excess L x y ≐ succ (pred (excess L x y))) :
    Γ ⊢[PRAAx] route L x y ≐ lengthOut L := by
  have z := (Common.congrSg off).eqTrans (sg_succ _)
  exact (congrAdd (congrMul ((congrMonus (.eqRefl one) z).eqTrans (monus_self _)) (.eqRefl _))
    (congrMul z (.eqRefl _))).eqTrans (by ipra_ring)

theorem send_hit (odd left right : Bool) (N L t u j k : PTm n) (b s : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L))
    (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    Γ ⊢[PRAAx] send left right N L j k b s ≐ target L t u (bit odd) := by
  have z := (Common.congrSg (fits _ _ _ (retained odd L t u _ _ ht hu h))).eqTrans sg_zero
  have read := TerminalVacuumJacobiSigmaParitySource.unique odd L t u _ _ ht hu h
  have code := congrAdd (congrMul (.eqRefl two) (congrAdd
    (congrMul (.eqRefl (count L)) read.andE₂.andE₁) read.andE₂.andE₂)) read.andE₁
  exact (congrAdd (congrMul ((congrMonus (.eqRefl one) z).eqTrans (monus_zero _)) code)
    (congrMul z (.eqRefl (lengthOut L)))).eqTrans (by unfold target tag TerminalVacuumJacobiSigmaParityOrdinal.rectangle; ipra_ring)

theorem receive_hit (odd left right : Bool) (N L H t u j k : PTm n) (b s : ZT n)
    (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    Γ ⊢[PRAAx] receive odd N L H t u b s ≐ source H j k (bit left) (bit right) := by
  have z := TerminalVacuumJacobiSigmaParityTarget.unique odd left right N L t u j k b s h
  exact congrAdd (congrMul (.eqRefl two) (congrAdd (congrMul (.eqRefl two)
    (congrAdd (congrMul (.eqRefl H) z.andE₁.andE₂) z.andE₂.andE₂)) z.andE₁.andE₁)) z.andE₂.andE₁

#print axioms drop_index
#print axioms send_hit
#print axioms receive_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRoute
