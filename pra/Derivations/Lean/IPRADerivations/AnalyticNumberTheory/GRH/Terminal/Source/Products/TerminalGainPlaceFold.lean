import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainMangoldtFold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum
import IPRADerivations.Core.EvalTactics

/-! Use the actual dense Mangoldt sum at a source place while
retaining its original prime-exponent local gain. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceFold

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open TerminalOriginalPrimeGain (partnerAt selected)
open TerminalOriginalPrimeGainSum (data subst_data placeData subst_placeData localSum subst_localSum powerBody)
open TerminalGainPlaceArithmetic (denseTerm source_at)
open TerminalGainMangoldtFold (denseWeighted primeWeighted primeTerm prime_weighted_at)
open PrimeRemainderPlaceWeights (placeWeight subst_placeWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_gcd {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd,subst_ex2,PTm.subst_succ]

private theorem subst_partnerAt {m : ℕ} (σ : Fin n → PTm m) (Q j τ : PTm n) :
    Syn.subst σ (partnerAt Q j τ) = partnerAt (Syn.subst σ Q) (Syn.subst σ j) (Syn.subst σ τ) := by
  simp only [partnerAt,subst_gcd,rem,subst_ap2,subst_eqb,PTm.subst_mul,PTm.subst_add,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one]

ipra_subst denseTerm [subst_partnerAt,TerminalOriginalPrimeGainSum.subst_selected,subst_placeWeight,
  subst_inst2,fact,quo,subst_ap2]

def parameters (d Q places x N b Y τ : PTm n) :=
  placeData (data d zero Q places x N b) Y τ

ipra_subst parameters [subst_placeData,subst_data]

private def atNumber (j z : PTm n) :=
  let z₀ := fstT z
  let rhs := sndT z₀
  let lower := sndT rhs
  let bounds := fstT lower
  denseTerm (fstT (fstT z₀)) (fstT (fstT rhs)) (sndT (fstT rhs)) (fstT bounds)
    (sndT bounds) (sndT lower) (fstT (sndT z)) (sndT (sndT z)) j

ipra_subst atNumber [subst_denseTerm]

def denseBody : PTm 2 := atNumber (var 0) (var 1)

theorem dense_at (d Q places x N b Y τ j : PTm n) :
    Γ ⊢[PRAAx] inst2 denseBody j (parameters d Q places x N b Y τ) ≐ denseTerm d Q places x N b Y τ j := by
  ipra_eval [denseBody,subst_atNumber]
  dsimp only [atNumber,parameters,placeData,data]
  ipra_pair_simp

theorem power_sum_at (d p Q places x N b Y τ : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    let z := parameters d Q places x N b Y τ
    Γ ⊢[PRAAx] ap2 (sumF (TerminalGainPrimePowerFold.powerBody denseBody)) (binaryLength N) (pairT N (pairT p z)) ≐
      localSum N (data d p Q places x N b) Y τ := by
  intro z
  unfold localSum
  ipra_sum_congr [_inside] with [hd,odd,hp,hQ,hx,hN,hb,div,hY]
    using [z,subst_parameters,subst_data,subst_placeData]
  let Δ := lt (var 0) (binaryLength (Syn.shift N))::Γ.map Fm.shift
  let e : PTm (n+1) := var 0
  let j := pw (Syn.shift p) e
  let z' := parameters (Syn.shift d) (Syn.shift Q) (Syn.shift places)
    (Syn.shift x) (Syn.shift N) (Syn.shift b) (Syn.shift Y) (Syn.shift τ)
  have pwRead := TerminalGainPrimePowerFold.power_at (Γ := Δ) denseBody e (Syn.shift N) (Syn.shift p) z'
  have value := dense_at (Γ := Δ) (Syn.shift d) (Syn.shift Q) (Syn.shift places)
    (Syn.shift x) (Syn.shift N) (Syn.shift b) (Syn.shift Y) (Syn.shift τ) j
  have source := source_at (Syn.shift d) (Syn.shift p) e (Syn.shift Q) (Syn.shift places)
    (Syn.shift x) (Syn.shift N) (Syn.shift b) (Syn.shift Y) (Syn.shift τ) hd odd hp hQ hx hN hb div hY
  have exactRow := TerminalOriginalPrimeGainSum.power_term_at (Γ := Δ) (Syn.shift d) (Syn.shift p) e
    (Syn.shift Q) (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b) (Syn.shift Y) (Syn.shift τ)
  exact pwRead.eqTrans ((congrMul (.eqRefl _) value).eqTrans (exactRow.eqTrans source).eqSymm)

theorem weighted_at (w : PTm 2) (d p Q places x N b Y τ z : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    Γ ⊢[PRAAx] inst2 (primeWeighted denseBody w) p (pairT N (pairT (parameters d Q places x N b Y τ) z)) ≐
      (isP p*inst2 w p z)*localSum N (data d p Q places x N b) Y τ := by
  refine (prime_weighted_at denseBody w N p _ z).eqTrans ?_
  unfold primeTerm
  refine .orE (isP_01 p) ?_ ?_
  · ipra_branch composite
    have zeroWeight : (isP p ≐ zero)::Γ ⊢[PRAAx] isP p*inst2 w p z ≐ zero := mul_eq_zero_of_left composite
    exact (mul_eq_zero_of_left zeroWeight).eqTrans (mul_eq_zero_of_left zeroWeight).eqSymm
  · ipra_branch primeBit with [hd,odd,hQ,hx,hN,hb,div,hY]
    exact congrMul (.eqRefl _)
      (power_sum_at d p Q places x N b Y τ hd odd (prime_of_isP primeBit) hQ hx hN hb div hY)

private def sourceTerm (w : PTm 2) (p packed : PTm n) :=
  let u := fstT packed
  let z := fstT u
  let right := sndT z
  let N := sndT (fstT (sndT right))
  let point := sndT u
  let payload := pairT (pairT (fstT (fstT z)) p) right
  (isP p*inst2 w p (sndT packed))*localSum N payload (fstT point) (sndT point)

ipra_subst sourceTerm [subst_isP,subst_inst2,subst_localSum]

def sourceBody (w : PTm 2) : PTm 2 := sourceTerm w (var 0) (var 1)

theorem source_body_at (w : PTm 2) (d p Q places x N b Y τ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourceBody w) p (pairT (parameters d Q places x N b Y τ) z) ≐
      (isP p*inst2 w p z)*localSum N (data d p Q places x N b) Y τ := by
  ipra_eval [sourceBody,subst_sourceTerm]
  dsimp only [sourceTerm,parameters,placeData,data]
  ipra_pair_simp

/-- The complete original weighted place sum is the dense native
Mangoldt sum at its unchanged local order. -/
theorem source_sum (w : PTm 2) (d Q places x N b Y τ z : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) :
    let input := pairT (parameters d Q places x N b Y τ) z
    Γ ⊢[PRAAx] ap2 (sumF (denseWeighted denseBody w)) N input ≐ ap2 (sumF (sourceBody w)) N input := by
  intro input
  refine (TerminalGainMangoldtFold.exchange denseBody w N (parameters d Q places x N b Y τ) z).eqTrans ?_
  ipra_sum_congr [_inside] with [hd,odd,hQ,hx,hN,hb,div,hY] using [input,subst_parameters]
  let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
  let sh := @Syn.shift PTm _ n
  have row := weighted_at (Γ := Δ) w (sh d) (var 0) (sh Q) (sh places)
    (sh x) (sh N) (sh b) (sh Y) (sh τ) (sh z) hd odd hQ hx hN hb div hY
  exact row.eqTrans (source_body_at w (sh d) (var 0) (sh Q) (sh places) (sh x) (sh N) (sh b) (sh Y) (sh τ) (sh z)).eqSymm

#print axioms source_sum
#print axioms weighted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceFold
