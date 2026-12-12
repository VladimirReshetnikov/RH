import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceFold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeGainTranspose

/-! Convert a weighted determinant gain column at a fixed source
place to its original dense prime sum. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open TerminalOriginalPrimeGainSum (localSum data subst_data subst_localSum)
open TerminalGainPlaceFold (denseBody parameters subst_parameters sourceBody source_body_at source_sum)
open TerminalGainMangoldtFold (denseWeighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (w : PTm 2) (d Q places x N b Y τ z : PTm n) :=
  ap2 (sumF (denseWeighted denseBody w)) N (pairT (parameters d Q places x N b Y τ) z)

ipra_subst value [subst_parameters,subst_ap2]

def weights (w h : PTm 2) (N y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    (inst2 w (var 0) (Syn.shift y) ≐ isP (var 0)*inst2 h (var 0) (Syn.shift z)))

ipra_subst weights [Syn.subst_shift,Syn.shift_subst,subst_isP,subst_inst2]

/-- A weighted place column retains its original cutoff and local
order. The factor handles the source unit and class-one filters. -/
theorem as_dense (f pData w h : PTm 2) (C d Q places x N b Y τ y z : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b))
    (logs : Γ ⊢[PRAAx] weights w h N y z)
    (read : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (Syn.shift τ) (inst2 pData (var 0) (Syn.shift y)) ≐
        Syn.shift C*localSum (Syn.shift N)
          (data (Syn.shift d) (var 0) (Syn.shift Q) (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b))
          (Syn.shift Y) (Syn.shift τ)))) :
    Γ ⊢[PRAAx] inst2 (pB (TerminalPrimeGainTranspose.matrix f pData w)) τ (pairT N y) ≐
      C*value h d Q places x N b Y τ z := by
  let A := TerminalPrimeGainTranspose.matrix f pData w
  let x' := pairT (parameters d Q places x N b Y τ) z
  refine (pB_at A τ N y).eqTrans ?_
  have scaled := sum_scale_bounded (Γ := Γ) (colB A) (sourceBody h) N C x' (pairT τ y) (by
    ipra_enter [inside] using [x',subst_parameters]
    let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
    let sh (t : PTm n) := Syn.shift t
    let p : PTm (n+1) := var 0
    rw [inst2_colB]
    have input := congrInst3 A (.eqRefl p) (fst_pair (Γ := Δ) (sh τ) (sh y)) (snd_pair (sh τ) (sh y))
    have matrixRead := TerminalPrimeGainTranspose.entry f pData w p (sh τ) (sh y)
    have first := read.allOpen.wk.impE inside
    have second := (show Γ ⊢[PRAAx] weights w h N y z from logs).allOpen.wk.impE inside
    have src := source_body_at (Γ := Δ) h (sh d) p (sh Q) (sh places) (sh x) (sh N) (sh b) (sh Y) (sh τ) (sh z)
    rw [matrixRead] at input
    refine input.eqTrans ((congrMul first second).eqTrans ?_)
    refine Prf.eqTrans ?_ (congrMul (.eqRefl (sh C)) src).eqSymm
    ipra_ring)
  exact scaled.eqTrans (congrMul (.eqRefl C) (source_sum h d Q places x N b Y τ z hd odd hQ hx hN hb div hY).eqSymm)

#print axioms as_dense

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceColumn
