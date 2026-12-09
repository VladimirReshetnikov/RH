import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsRounding

/-!
# The prime weights of two smoothing sources: meshes `M, M'`, horizons `H, H'`

Notation of `NodeCoefficientsRounding`: `w(p; M, F) = S(Mp, F) ∸ S(M, F)` (`weight M F p`), the
cleared rational logarithm of `p` at mesh `1/M` and denominator `F`. Two smoothing sources with the
same twist and modulus store the prime weights `w = w(p; M, H!)` and `w' = w(p; M', H'!)`; their
normalised coefficients are `w/F` and `w'/F'` (`F = H!`, `F' = H'!`).

## The estimate

Move both weights to the common factorial `G = L!`, `L ≥ H, H', MM'p` (`weight_rounding`: an error
of `Mp/F`, resp. `M'p/F'`), and compare the two meshes at `G` through the common refinement `MM'`
(`LogRefinement.log_difference_bounds`: `λ_M ≤ λ_{MM'} ≤ λ_M + 1/M`, and the same for `M'`). With
`p ≤ k` this gives, cleared (`weight_close`):

    M M' · |w F' − w' F| ≤ E,
    E = meshError M M' F F' k = M M' (M' k F + M k F' + M F' + M' F) + (M + M') F F',

that is

    |w/F − w'/F'| ≤ 1/M + 1/M' + (M k + M)/F + (M' k + M')/F'.

The mesh terms `1/M + 1/M'` are the harmonic-difference error of the two discretisations of
`log p`; the horizon terms are the floor rounding of a horizon smaller than `Mp`. Neither source
has to be finer than the other, and no divisibility between the meshes is used.

## Results (arbitrary terms, arbitrary context)

* `weight_chain`, `cancel_chain`: the two algebraic steps;
* `weight_close_one`: `M'(wF') ≤ M'(w'F) + M'²pF + FF' + MM'F'` for any common `L`;
* `weight_close`: the symmetric cleared estimate above for `1 ≤ p ≤ k`, `1 ≤ M, M'`.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open NodeCoefficientsRounding (weight weight_split weight_rounding fact_dvd_fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The cleared error of the comparison of two prime weights at primes `p ≤ k`. -/
def meshError (M M' F F' k : PTm n) : PTm n :=
  M * M' * (M' * k * F + M * k * F' + M * F' + M' * F) + (M + M') * (F * F')

/-- The chain `c·w ≤ w_G(M) + cM ≤ w_G(MM') + cM ≤ w_G(M') + ⌊G/M'⌋ + cM ≤ c'w' + c'M'p + ⌊G/M'⌋ + cM`. -/
theorem weight_chain (M M' p F F' G c c' : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (rA : Γ ⊢[PRAAx] le (c * weight M F p) (weight M G p + c * M))
    (rB : Γ ⊢[PRAAx] le (weight M' G p) (c' * weight M' F' p + c' * (M' * p)))
    (b1 : Γ ⊢[PRAAx] le (S (M * p) G + S (M' * M) G) (S (M' * (M * p)) G + S M G))
    (b2 : Γ ⊢[PRAAx] le (S (M * (M' * p)) G + S M' G) (S (M * M') G + S (M' * p) G + quo G M')) :
    Γ ⊢[PRAAx] le (c * weight M F p) (c' * weight M' F' p + c' * (M' * p) + quo G M' + c * M) := by
  have sM := weight_split M G p hp
  have sM' := weight_split M' G p hp
  have t1 : Γ ⊢[PRAAx] S (M' * M) G ≐ S (M * M') G := congrAp2 (sumF hB) (mul_comm _ _) (.eqRefl _)
  have t2 : Γ ⊢[PRAAx] S (M' * (M * p)) G ≐ S (M * (M' * p)) G :=
    congrAp2 (sumF hB) (by ipra_ring) (.eqRefl _)
  ipra_le sl rA + sl b1 + sl b2 + sl rB with natEq sM - natEq sM' - natEq t2 + natEq t1

/-- Clearing the chain by `F F' M'` and the common denominator `G = cF = c'F'`. -/
theorem cancel_chain (w w' c c' F F' G M M' p Q : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (e1 : Γ ⊢[PRAAx] G ≐ c * F) (e2 : Γ ⊢[PRAAx] G ≐ c' * F')
    (hQ : Γ ⊢[PRAAx] le (Q * M') G)
    (chain : Γ ⊢[PRAAx] le (c * w) (c' * w' + c' * (M' * p) + Q + c * M)) :
    Γ ⊢[PRAAx] le (M' * (w * F')) (M' * (w' * F) + M' * M' * p * F + F * F' + M * M' * F') := by
  refine Common.mul_cancel_le hG ?_
  ipra_le 𝔞 F * 𝔞 F' * 𝔞 M' * sl chain + 𝔞 F * 𝔞 F' * sl hQ with
    (𝔞 M' * 𝔞 w' * 𝔞 F + 𝔞 M' * 𝔞 M' * 𝔞 p * 𝔞 F) * natEq e2 +
      (𝔞 M * 𝔞 M' * 𝔞 F' - 𝔞 M' * 𝔞 w * 𝔞 F') * natEq e1

/-- **One direction of the weight comparison** at any common factorial argument `L`. -/
theorem weight_close_one (M M' H H' p L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M') (hp : Γ ⊢[PRAAx] le one p)
    (hH : Γ ⊢[PRAAx] le H L) (hH' : Γ ⊢[PRAAx] le H' L)
    (hL : Γ ⊢[PRAAx] le (M' * (M * p)) L) (hL' : Γ ⊢[PRAAx] le (M * (M' * p)) L) :
    Γ ⊢[PRAAx] le (M' * (weight M (fact H) p * fact H'))
      (M' * (weight M' (fact H') p * fact H) + M' * M' * p * fact H + fact H * fact H' +
        M * M' * fact H') := by
  have e1 : Γ ⊢[PRAAx] fact L ≐ quo (fact L) (fact H) * fact H := (fact_dvd_fact hH).eqTrans (mul_comm _ _)
  have e2 : Γ ⊢[PRAAx] fact L ≐ quo (fact L) (fact H') * fact H' :=
    (fact_dvd_fact hH').eqTrans (mul_comm _ _)
  have hMp : Γ ⊢[PRAAx] le M (M * p) := le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hp)
  have hM'p : Γ ⊢[PRAAx] le M' (M' * p) :=
    le_congr (Common.mul_one_right M') (.eqRefl _) (mul_le_mul_left M' hp)
  have b1 := LogRefinement.log_difference_bounds (Common.pos_of_one_le hM) hMp (Common.pos_of_one_le hM') hL
  have b2 := LogRefinement.log_difference_bounds (Common.pos_of_one_le hM') hM'p (Common.pos_of_one_le hM) hL'
  have chain := weight_chain M M' p (fact H) (fact H') (fact L) (quo (fact L) (fact H)) (quo (fact L) (fact H'))
    hp (weight_rounding M p _ (fact H) (fact L) hp e1).andE₁
    (weight_rounding M' p _ (fact H') (fact L) hp e2).andE₂ b1.andE₁ b2.andE₂
  exact cancel_chain _ _ _ _ (fact H) (fact H') (fact L) M M' p (quo (fact L) M')
    (GammaEulerMesh.factorial_positive L) e1 e2 (Division.quo_mul_le (Common.pos_of_one_le hM')) chain

/-- Both directions, with the error `meshError` at `p ≤ k`. Algebraic step. -/
theorem symmetric_error (M M' F F' w w' p k : PTm n) (hpk : Γ ⊢[PRAAx] le p k)
    (A : Γ ⊢[PRAAx] le (M' * (w * F')) (M' * (w' * F) + M' * M' * p * F + F * F' + M * M' * F'))
    (B : Γ ⊢[PRAAx] le (M * (w' * F)) (M * (w * F') + M * M * p * F' + F' * F + M' * M * F)) :
    Γ ⊢[PRAAx] le (M * M' * (w * F')) (M * M' * (w' * F) + meshError M M' F F' k) ⋏
      le (M * M' * (w' * F)) (M * M' * (w * F') + meshError M M' F F' k) := by
  unfold meshError
  exact .andI
    (by ipra_le 𝔞 M * sl A + 𝔞 M * 𝔞 M' * 𝔞 M' * 𝔞 F * sl hpk + 𝔞 M * 𝔞 M' * 𝔞 M * 𝔞 k * 𝔞 F' +
      𝔞 M * 𝔞 M' * 𝔞 M' * 𝔞 F + 𝔞 M' * 𝔞 F * 𝔞 F')
    (by ipra_le 𝔞 M' * sl B + 𝔞 M * 𝔞 M' * 𝔞 M * 𝔞 F' * sl hpk + 𝔞 M * 𝔞 M' * 𝔞 M' * 𝔞 k * 𝔞 F +
      𝔞 M * 𝔞 M' * 𝔞 M * 𝔞 F' + 𝔞 M * 𝔞 F * 𝔞 F')

/-- **The prime weights of two sources**: for `1 ≤ M, M'` and `1 ≤ p ≤ k`, with `F = H!`, `F' = H'!`,
`M M'·|w(p; M, F)·F' − w(p; M', F')·F| ≤ meshError M M' F F' k`. -/
theorem weight_close (M M' H H' p k : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hM' : Γ ⊢[PRAAx] le one M') (hp : Γ ⊢[PRAAx] le one p)
    (hpk : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] le (M * M' * (weight M (fact H) p * fact H'))
        (M * M' * (weight M' (fact H') p * fact H) + meshError M M' (fact H) (fact H') k) ⋏
      le (M * M' * (weight M' (fact H') p * fact H))
        (M * M' * (weight M (fact H) p * fact H') + meshError M M' (fact H) (fact H') k) := by
  have hH : Γ ⊢[PRAAx] le H (H + H' + M * (M' * p)) := by ipra_le 𝔞 H' + 𝔞 (M * (M' * p))
  have hH' : Γ ⊢[PRAAx] le H' (H + H' + M * (M' * p)) := by ipra_le 𝔞 H + 𝔞 (M * (M' * p))
  have hL : Γ ⊢[PRAAx] le (M' * (M * p)) (H + H' + M * (M' * p)) := by ipra_le 𝔞 H + 𝔞 H'
  have hL' : Γ ⊢[PRAAx] le (M * (M' * p)) (H + H' + M * (M' * p)) := by ipra_le 𝔞 H + 𝔞 H'
  exact symmetric_error M M' (fact H) (fact H') _ _ p k hpk
    (weight_close_one M M' H H' p _ hM hM' hp hH hH' hL hL')
    (weight_close_one M' M H' H p _ hM' hM hp hH' hH hL' hL)

#print axioms weight_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsMesh
