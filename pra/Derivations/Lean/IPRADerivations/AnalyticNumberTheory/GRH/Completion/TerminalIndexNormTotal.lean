import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexUniform

/-! # The index and correction sums at one prime

Sum over the embeddings before comparing the three norms. Neither
correction needs to be uniform, and the two norms of the corrections
are charged just once, with their actual multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Foundations.SignedIncidence (constant_sum)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingCost (blend amount lift)
open TerminalEmbeddingSource (fees fees_at)
open TerminalGainFold (weighted)
open TerminalIndexEffective (request)
open TerminalIndexTable (table row subst_row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P T m u : PTm 1)

private theorem item (i p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (table s P T) one).val i (pairT p x))
      (ZT.ofNat (row s P T p x)) := by
  apply ZT.derive
  have a := TerminalIndexTable.at_prime (Γ := Γ) s P T i p x
  have z : inst2 (table s P T).neg i (pairT p x) = zero := by
    simp only [table,ZB.ofNat,inst2,PTm.subst_zero]
  have e : inst2 one i (pairT p x) = one := by simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  simp only [ZT.toZ_ofNat,ZB.toZ_val,weighted,inst2_mul,z,e,natEq a,Q.mk_mul,map_mul]
  simp

theorem index_sum (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fees (table s P T) one m).val p x)
      (ZT.ofNat (scalarAt m x*row s P T p x)) := by
  rw [fees_at]
  apply ZT.derive
  unfold TerminalEmbeddingMean.total
  refine (constant_sum (K := ZT.ofNat (row s P T p x)) ?_).trans ?_
  · ipra_enter [_hi] using [ZT.subst_ofNat,subst_row]
    exact item _ _ _ _ _ _
  · simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul]

theorem sum_at (G V : ZB) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fees (blend (table s P T) G V (lift u)) one m).val p x)
      (amount (scalarAt u x) (ZT.ofNat (scalarAt m x*row s P T p x))
        ((fees G one m).val p x) ((fees V one m).val p x)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (TerminalEmbeddingCost.at_prime _ _ _ _ _ _ _ _),
    ZT.toZ_eq (TerminalEmbeddingCost.at_embedding _ _ _ _ _ _)]
  simp only [amount,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (index_sum (Γ := Γ) s P T m p x)]

theorem combine (m P r u c t : PTm n) (q d g v G V E a b : ZT n)
    (e : Γ ⊢[PRAAx] ZT.eq q (d+ZT.ofNat u*g+v))
    (sum : Γ ⊢[PRAAx] ZT.eq E (amount u (ZT.ofNat (m*t)) G V))
    (gain : Γ ⊢[PRAAx] ZT.eq b (ZT.ofNat (two*r)*a))
    (cap : Γ ⊢[PRAAx] le (P*c) t)
    (gram : Γ ⊢[PRAAx] zle (-d) (ZT.ofNat m*(ZT.ofNat (two*c)-ZT.ofNat (two*r)*a)))
    (hg : Γ ⊢[PRAAx] zle (-(ZT.ofNat P*g)) G)
    (hv : Γ ⊢[PRAAx] zle (-(ZT.ofNat P*v)) V) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (m*P)*q)) (ZT.ofNat m*(E-ZT.ofNat (m*P)*b)) := by
  unfold amount at sum
  ipra_zle 𝔞 (m*P)*zsl gram + 𝔞 (m*u)*zsl hg + 𝔞 m*zsl hv + 𝔞 (two*m*m)*sl cap
    with 𝔞 m*ZT.toZ_eq sum - 𝔞 (m*m*P)*ZT.toZ_eq gain + 𝔞 (m*P)*ZT.toZ_eq e

#print axioms index_sum
#print axioms sum_at
#print axioms combine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
