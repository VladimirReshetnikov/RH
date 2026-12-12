import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSingleRank

/-! The local lattice needs the effective index at this prime, multiplied
by the number of translates and the power of the action. The rounded
valuation gain occurs twice per selected column. Only the index is
relaxed in passing to the paid table, even for signed volume charges. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEffectivePrice

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)
open QuarticTaylorBudgets (subst_strictBinaryLength)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingCost (blend at_embedding amount lift)
open private read_lift from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingCost
open TerminalGainCopies (copies)
open private constant_at from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCopies
open TerminalGainFold (weighted)
open TerminalIndexEffective (request exponentAt)
open TerminalIndexTable (row table at_prime)
open TerminalNewtonPrefix (subst_val)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h k r u : PTm 1) (G V : ZB)

ipra_subst exponentAt [SourceIndexArithmetic.subst_supportBit, SourceIndexProduct.subst_exponent,
  SourceIndexEffectiveProduct.numerator,SourceIndexProduct.levelExponent,subst_strictBinaryLength]
ipra_subst request [subst_exponentAt,subst_scalarAt]

def due (i p x : PTm n) :=
  let y := pairT p x
  ZT.ofNat (scalarAt P x*two*scalarAt r x)*s.rounded.val p x -
    (ZT.ofNat (two*request s P τ h p x) + ZT.ofNat (scalarAt u x)*G.val i y + V.val i y)

ipra_subst due [ZT.subst_add,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_val,subst_scalarAt,subst_request]

theorem copied (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((copiesAt s r).val p x) (ZT.ofNat (two*scalarAt r x)*s.rounded.val p x) := by
  apply ZT.derive
  simp only [copiesAt,copies,weighted,ZB.toZ_val,inst2_mul,constant_at,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  simp only [scalarAt,PTm.subst_mul,two,one,PTm.subst_zero,PTm.subst_succ,Q.mk_mul,map_mul]
  ring

theorem assigned (i p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blend (table s P (τ*k)) G V (lift u)).val i (pairT p x))
      (ZT.ofNat (two*row s P (τ*k) p x) + ZT.ofNat (scalarAt u x)*G.val i (pairT p x) +
        V.val i (pairT p x)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (at_embedding _ _ _ _ _ _)]
  have e := at_prime (Γ := Γ) s P (τ*k) i p x
  have z : inst2 (table s P (τ*k)).neg i (pairT p x) = zero := by
    simp only [table,ZB.ofNat,inst2,PTm.subst_zero]
  unfold amount
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,z,natEq e,
    natEq (read_lift (Γ := Γ) u p x),Q.mk_zero,map_zero,Q.mk_mul,map_mul,sub_zero]

theorem transfer (i p x : PTm n) (v : ZT n)
    (cap : Γ ⊢[PRAAx] le (request s P τ h p x) (row s P (τ*k) p x))
    (bound : Γ ⊢[PRAAx] zle (due s P τ h r u G V i p x) v) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (scalarAt P x)*(copiesAt s r).val p x)
      (v+(blend (table s P (τ*k)) G V (lift u)).val i (pairT p x)) := by
  unfold due at bound
  ipra_zle zsl bound + 𝔞 two*sl cap with
    ZT.toZ_eq (assigned (Γ := Γ) s P τ k u G V i p x) -
    𝔞 (scalarAt P x)*ZT.toZ_eq (copied (Γ := Γ) s r p x)

#print axioms assigned
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEffectivePrice
