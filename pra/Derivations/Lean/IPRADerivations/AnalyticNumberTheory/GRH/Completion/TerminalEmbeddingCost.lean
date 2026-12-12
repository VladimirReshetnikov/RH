import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedPrice

/-! At each local embedding charge the index twice, the inverse
denominator once per auxiliary column, and the volume ratio once.
This commutes with summation over embeddings and with weighting
by the prime logarithm. Negative volume charges are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGain (net aggregate)
open TerminalCorrectedPrice (cost)
open private at_row from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGain
open TerminalEmbeddingMean (total)
open TerminalEmbeddingSource (fees fees_at)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (u : PTm n) (i g z : ZT n) := ZT.ofNat two*i+ZT.ofNat u*g+z

def blend (I G Z : ZB) (u : PTm 1) :=
  net G (-(net I (-Z) two)) u

def lift (u : PTm 1) : PTm 1 := scalarAt u (sndT (var 0))

private theorem read_lift (u : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (lift u) (pairT p x) ≐ scalarAt u x := by
  simp only [lift,scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var]
  change Γ ⊢[PRAAx] scalarAt u (sndT (pairT p x)) ≐ scalarAt u x
  ipra_congr (scalarAt u (var 0) : PTm 1) with [snd_pair p x] using [subst_scalarAt]

private theorem net_value (a E : ZB) (u : PTm 1) (p x : PTm n) :
    ZT.toZ Γ ((net a E u).val p x) =
      ZT.toZ Γ (ZT.ofNat (scalarAt u x)*a.val p x-E.val p x) :=
  ZT.toZ_eq (at_row a E u p x)

private theorem neg_value (a : ZB) (p x : PTm n) :
    ZT.toZ Γ ((-a).val p x) = -ZT.toZ Γ (a.val p x) := by
  change ZT.toZ Γ (-(a.val p x)) = _
  rw [ZT.toZ_neg]

private theorem neg_total (a : ZB) (w : PTm 2) (m y : PTm n) :
    ZT.toZ Γ (total (-a) w m y) = -ZT.toZ Γ (total a w m y) :=
  ZB.toZ_sum_neg (weighted a w) m y

theorem at_embedding (I G Z : ZB) (u : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blend I G Z u).val p x)
      (amount (scalarAt u x) (I.val p x) (G.val p x) (Z.val p x)) := by
  apply ZT.derive
  unfold blend amount
  have h2 : scalarAt two x = two := by simp only [scalarAt,two,one,PTm.subst_zero,PTm.subst_succ]
  simp only [net_value,neg_value,ZT.toZ_sub,ZT.toZ_add,h2]
  ring

theorem combined (I G Z : ZB) (u : PTm 1) (w : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (total (blend I G Z u) w m y)
      (amount (scalarAt u y) (total I w m y) (total G w m y) (total Z w m y)) := by
  apply ZT.derive
  unfold blend amount total
  have h (a : ZB) := neg_total (Γ := Γ) a w m y
  have h2 : scalarAt two y = two := by simp only [scalarAt,two,one,PTm.subst_zero,PTm.subst_succ]
  unfold total at h
  simp only [ZT.toZ_eq (aggregate (Γ := Γ) G (-(net I (-Z) two)) u w m y),
    ZT.toZ_eq (aggregate (Γ := Γ) I (-Z) two w m y),h,ZT.toZ_sub,ZT.toZ_add,h2]
  ring

theorem at_prime (I G Z : ZB) (u m : PTm 1) (w : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fees (blend I G Z (lift u)) w m).val p x)
      ((blend (fees I w m) (fees G w m) (fees Z w m) u).val p x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (at_embedding _ _ _ _ _ _),fees_at,fees_at,fees_at,fees_at,
    ZT.toZ_eq (combined _ _ _ _ _ _ _)]
  simp only [amount,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,natEq (read_lift (Γ := Γ) u p x)]

private theorem exchange (A B : ZB) (w : PTm 2) (m x : PTm n)
    (eq : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      ZT.eq (A.val (var 0) (Syn.shift x)) (B.val (var 0) (Syn.shift x)))) :
    ZT.toZ Γ (total A w m x) = ZT.toZ Γ (total B w m x) := by
  apply ZB.toZ_sum_congr
  ipra_enter [hi]
  have h := ZT.toZ_eq (eq.allOpen.wk.impE hi)
  apply ZT.derive
  simp only [weighted,ZB.toZ_val,inst2_mul,Q.mk_mul,map_mul] at h ⊢
  rw [← sub_mul,← sub_mul]
  exact congrArg (· * _) h

variable {Δ : List (Fm PTm 1)}

theorem paid (I G Z : ZB) (u m : PTm 1) (w : PTm 2) (N S D M L : PTm 1) (i g z δ : ZT 1)
    (hi : Δ ⊢[PRAAx] cost (fees I w m) N S D M L i)
    (hg : Δ ⊢[PRAAx] cost (fees G w m) N S D M L g)
    (hz : Δ ⊢[PRAAx] cost (fees Z w m) N S D M L z)
    (fit : Δ ⊢[PRAAx] zle (amount u i g z) δ) :
    Δ ⊢[PRAAx] cost (fees (blend I G Z (lift u)) w m) N S D M L δ := by
  have sum := exchange (Γ := Δ) (fees (blend I G Z (lift u)) w m)
    (blend (fees I w m) (fees G w m) (fees Z w m) u) (column M L) N (var 0)
    (by ipra_enter [_hp]; exact at_prime _ _ _ _ _ _ _ _)
  have eq := combined (Γ := Δ) (fees I w m) (fees G w m) (fees Z w m) u (column M L) N (var 0)
  rw [at_variable] at eq
  have combinedCost := sum.trans (ZT.toZ_eq eq)
  unfold total at combinedCost
  unfold cost at hi hg hz ⊢
  refine zle_congr ?_ rfl (u := ZT.ofNat D*amount u
    ((weighted (fees I w m) (column M L)).sum N (var 0))
    ((weighted (fees G w m) (column M L)).sum N (var 0))
    ((weighted (fees Z w m) (column M L)).sum N (var 0))) ?_
  · rw [ZT.toZ_mul,ZT.toZ_mul,combinedCost]
  · unfold amount at fit ⊢
    ipra_zle 𝔞 two*zsl hi + 𝔞 u*zsl hg + zsl hz + 𝔞 (S*fact L)*zsl fit

#print axioms at_prime
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingCost
