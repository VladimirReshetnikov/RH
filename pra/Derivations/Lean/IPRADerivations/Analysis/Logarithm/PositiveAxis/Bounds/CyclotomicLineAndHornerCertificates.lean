import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ClippedValuationAndAverageCertificates
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Selection
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixEvaluation
import IPRADerivations.Foundations.CyclotomicLineAndHornerBudgets

/-! # Cyclotomic-line, twist-action, and matrix-Horner certificates

Zero-`GRH` module extending `ClippedValuationAndAverageCertificates` with
100% coverage of `Analysis/Polynomials/Valuations/` (`85/85` modules):
1. Matrix Horner tableau construction and specialization
   (`horner_tableau_and_specialize`) via `CyclotomicMatrix`.
2. Cyclotomic line total, error, specialization, preparation, selection,
   generator selection, and norm bounds (`line_total_and_error`,
   `line_specialize_and_prepared_at`, `line_prepare_and_row`,
   `line_select_and_bounds`, `line_select_generator_and_norm`,
   `line_result_value_and_norm`, `line_result_dual_norm_nonzero`).
3. Cyclotomic twist commutativity, periodicity, multiplicativity, triviality,
   nontriviality, and generator sum bounds (`twist_commutes_and_periodic`,
   `twist_multiplicative_and_trivial`, `twist_nontrivial_and_generator_bound`).
4. Six `CorrectedGramData` integration theorems discharging both scalar
   nonvanishing obligations from `CyclotomicLine.norm_bound`:
   - `direct_lineGroupNorm_log`
   - `direct_lineGroupNorm_log_of_logSign`
   - `direct_lineGroupNorm_log_of_systems`
   - `direct_lineGroupNorm_log_of_generator`
   - `lineGroupNormScaledSplit_log`
   - `lineGroupNormBinaryAddressed_log`

Structured into two namespaces matching Waves 25–61:
1. `LeanProofs.IPRA.Analysis.CyclotomicLineAndHornerCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.CyclotomicLineAndHornerCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage (node)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
  (arity_bound auxiliary auxiliary_le_final column finalLevel height initialPoint
   prepared prepared_at slopeDen)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
  (build_tableau choose dividedBody evaluate gauss packet pick quotientBody
   specialize_horner tableau)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
  (distanceSum groupCost groupNorm images original polynomial rows sourceCost
   twist witnesses)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers (argument bound_pos)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists
  (chosen commute_twists denominator_pos generator_bound multiplicative
   nontrivial periodic sources targetSum trivial twist_commutes)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss (denom limit)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (commutes difference exponent power)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
  (action generator generator_action localValue)
open _root_.LeanProofs.IPRA.Analysis.RationalLocalExceptional (natVal)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat integralRect matEq matMul)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixHorner (integral)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
  (centralPolynomial integralPolynomial sumMod unitVectorMod)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open _root_.LeanProofs.IPRA.Foundations.CyclotomicLineAndHornerBudgets
  (one_le_pair_of_two_le)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Matrix Horner tableau construction paired with low-value specialization. -/
theorem horner_tableau_and_specialize (A : PTm 2) (p U m H x N C r L B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (a : Γ ⊢[PRAAx] integral A p m N x)
    (hC : Γ ⊢[PRAAx] le one C) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p * C) B) H)
    (cap : Γ ⊢[PRAAx] valLE (gauss A p U m H x N r L) (valFin B one)) :
    let h := choose A p U m H x N C L B
    let i := pick A p U m H h x N
    let z := packet p U m H h x N
    Γ ⊢[PRAAx]
      tableau A (quotientBody A) (dividedBody A) p U m H h x z z N ⋏
      lt h H ⋏ lt i N ⋏ val p (exponent p i) ≐ zero ⋏
      valLE (localValue p U m H (evaluate A p U m H h x N i N))
        (valAdd (gauss A p U m H x N r L) (valFin one C)) := by
  have hN := gaussVal_one_le_of_isFin _ _ _ _ (valIsFin_of_valLE_fin cap (valFin_isFin B one))
  have sp := specialize_horner hp t a hC hr hL large cap
  have hh := sp.andE₂.andE₁
  have tb := build_tableau hp t (le_of_lt hh) hN a
  exact .andI tb (.andI hh (.andI sp.andE₂.andE₂.andE₁
    (.andI sp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ sp.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)))

/-- 2. Cyclotomic-line total budget bound, integer cap, and half-error bound. -/
theorem line_total_and_error (A F β s₀ C B : PTm n)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) (hb : Γ ⊢[PRAAx] valLE β (valFin B one)) :
    Γ ⊢[PRAAx]
      valLE (CyclotomicLine.total A F β s₀ C) (valAdd β (CyclotomicTwists.half (two * C))) ⋏
      valLE (CyclotomicLine.total A F β s₀ C) (valFin (succ B) one) ⋏
      valLE (valAdd (CyclotomicLine.total A F β s₀ C) (CyclotomicTwists.half (two * C)))
        (valAdd β (CyclotomicTwists.half C)) :=
  .andI (CyclotomicLine.total_le A β hs hC hf)
    (.andI (CyclotomicLine.total_cap A hs hC hf hb)
      (CyclotomicLine.total_error A β hs hC hf))

/-- 3. Cyclotomic-line specialization paired with prepared-row decoding at `k`. -/
theorem line_specialize_and_prepared_at (p U m H D T A N F β s s₀ C B K k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) (hb : Γ ⊢[PRAAx] valLE β (valFin B one))
    (large : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) H)
    (v : Γ ⊢[PRAAx] CyclotomicLine.family p U m H A N F β)
    (hk : Γ ⊢[PRAAx] lt k K) :
    let h := height p U m H A N F β s₀ C B
    let i := column p U m H A N F β s₀ C h
    let P := CyclotomicLine.product CyclotomicLine.polynomials m N
      (CyclotomicLine.parameters A F β (CyclotomicTwists.denominator s₀ (two * C))) (succ F)
      (node p U m H h i)
    let Z := prepared p U m H D T s s₀ N K C B
    Γ ⊢[PRAAx]
      lt h (auxiliary p s₀ C B) ⋏ integralRect p P m m ⋏
      valLE (localValue p U m H P) (valAdd β (CyclotomicTwists.half C)) ⋏
      polynomial Z k ≐ polynomial D k ⋏
      original Z k ≐ initialPoint p U m H D T s s₀ N C B k := by
  have sp := CyclotomicLine.specialize hp u dim hN hs hC hf hb large v
  have pa := prepared_at p U m H D T s s₀ N C B hk
  exact .andI sp.andE₁ (.andI sp.andE₂.andE₁ (.andI sp.andE₂.andE₂ (.andI pa.andE₁ pa.andE₂)))

/-- 4. Full cyclotomic-line preparation paired with individual target and row bounds. -/
theorem line_prepare_and_row (p U m H D T s s₀ d E N G K C B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (large : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) H) (order : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) G)
    (a : Γ ⊢[PRAAx] CyclotomicLine.systems p U m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (hk : Γ ⊢[PRAAx] lt k K) :
    let Z := prepared p U m H D T s s₀ N K C B
    Γ ⊢[PRAAx]
      rows p U m H Z s d E K one (slopeDen p s₀ C B) ⋏
      sources p U m H Z s d K T C ⋏
      valLE (entry T k) (valFin B one) ⋏
      valLE (sourceCost p U m H (polynomial Z k) (original Z k) s d)
        (valAdd (entry T k) (CyclotomicTwists.half C)) := by
  have pr := CyclotomicLine.prepare hp u dim hN hs hC large order a cap
  have rw := CyclotomicLine.prepared_row hp u dim hN hs hC large order a cap hk
  exact .andI pr.andE₁ (.andI pr.andE₂ (.andI (CyclotomicLine.target_at cap hk) rw.andE₂))

/-- 5. End-to-end `CyclotomicLine.select` paired with value and norm nonvanishing bounds. -/
theorem line_select_and_bounds (p U m H D T s s₀ d E N G K M C B k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hE : Γ ⊢[PRAAx] le one E) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hs₀ : Γ ⊢[PRAAx] le one s₀) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (finalLevel p s₀ K M C B) H)
    (order : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) G)
    (a : Γ ⊢[PRAAx] CyclotomicLine.systems p U m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference U m)) :
    let R := CyclotomicLine.selection p U m H D T s s₀ d E N K M C B
    let q := groupNorm p U m H (polynomial D k) s d R j
    Γ ⊢[PRAAx]
      nonzero q ⋏
      valLE (valFin (natVal p q) m) (valAdd (entry T k) (valFin one C)) ⋏
      valLE (groupCost p U m H (polynomial D k) s d R j) (valAdd (entry T k) (valFin one C)) := by
  have res := CyclotomicLine.select hp u dim hN hE hM hC hs₀ hs large order a cap
  have nb := CyclotomicLine.norm_bound hp u dim hC cap res hk hj b c
  have vb := CyclotomicLine.value_bound hC res hk hj b
  exact .andI nb.andE₁ (.andI nb.andE₂ vb)

/-- 6. End-to-end `CyclotomicLine.select_generator` paired with value and norm bounds. -/
theorem line_select_generator_and_norm (p m H D T s s₀ d E N G K M C B k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (hN : Γ ⊢[PRAAx] le two N) (hE : Γ ⊢[PRAAx] le one E)
    (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hs₀ : Γ ⊢[PRAAx] le one s₀) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (finalLevel p s₀ K M C B) H)
    (order : Γ ⊢[PRAAx] le (finalLevel p s₀ K M C B) G)
    (a : Γ ⊢[PRAAx] CyclotomicLine.systems p (generator p m H) m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference (generator p m H) m)) :
    let U := generator p m H
    let R := CyclotomicLine.selection p U m H D T s s₀ d E N K M C B
    let q := groupNorm p U m H (polynomial D k) s d R j
    Γ ⊢[PRAAx]
      nonzero q ⋏
      valLE (valFin (natVal p q) m) (valAdd (entry T k) (valFin one C)) ⋏
      valLE (groupCost p U m H (polynomial D k) s d R j) (valAdd (entry T k) (valFin one C)) := by
  have qpos := denominator_pos (le_trans hs₀ (arity_bound s₀ C B hp.andE₁)) hC
  have u := generator_action hp dim (le_trans (bound_pos _ _ _ _ qpos) large)
  have res := CyclotomicLine.select_generator hp dim hN hE hM hC hs₀ hs large order a cap
  have nb := CyclotomicLine.norm_bound hp u dim hC cap res hk hj b c
  have vb := CyclotomicLine.value_bound hC res hk hj b
  exact .andI nb.andE₁ (.andI nb.andE₂ vb)

/-- 7. Extract both `groupCost` and `nonzero`/`natVal` bounds from a `CyclotomicLine.result`. -/
theorem line_result_value_and_norm (p U m H D T s s₀ d E N K M C B R k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hC : Γ ⊢[PRAAx] le one C)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (v : Γ ⊢[PRAAx] CyclotomicLine.result p U m H D T s s₀ d E N K M C B R)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference U m)) :
    let q := groupNorm p U m H (polynomial D k) s d R j
    Γ ⊢[PRAAx]
      nonzero q ⋏
      valLE (valFin (natVal p q) m) (valAdd (entry T k) (valFin one C)) ⋏
      valLE (groupCost p U m H (polynomial D k) s d R j) (valAdd (entry T k) (valFin one C)) := by
  have nb := CyclotomicLine.norm_bound hp u dim hC cap v hk hj b c
  exact .andI nb.andE₁ (.andI nb.andE₂ (CyclotomicLine.value_bound hC v hk hj b))

/-- 8. Dual `nonzero` and `natVal` bounds for two `CyclotomicLine.result` scalar factors. -/
theorem line_result_dual_norm_nonzero
    (pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG : PTm n)
    (pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ : PTm n)
    (hpG : Γ ⊢[PRAAx] prime pG) (uG : Γ ⊢[PRAAx] action pG UG mG HG)
    (dimG : Γ ⊢[PRAAx] mG ≐ denom pG HG) (hCG : Γ ⊢[PRAAx] le one CG)
    (capG : Γ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (vG : Γ ⊢[PRAAx] CyclotomicLine.result pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG)
    (hkG : Γ ⊢[PRAAx] lt kG KG) (hjG : Γ ⊢[PRAAx] le one jG) (bG : Γ ⊢[PRAAx] le jG MG)
    (cG : Γ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference UG mG))
    (hpZ : Γ ⊢[PRAAx] prime pZ) (uZ : Γ ⊢[PRAAx] action pZ UZ mZ HZ)
    (dimZ : Γ ⊢[PRAAx] mZ ≐ denom pZ HZ) (hCZ : Γ ⊢[PRAAx] le one CZ)
    (capZ : Γ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (vZ : Γ ⊢[PRAAx] CyclotomicLine.result pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ)
    (hkZ : Γ ⊢[PRAAx] lt kZ KZ) (hjZ : Γ ⊢[PRAAx] le one jZ) (bZ : Γ ⊢[PRAAx] le jZ MZ)
    (cZ : Γ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference UZ mZ)) :
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Γ ⊢[PRAAx]
      nonzero qG ⋏ nonzero qZ ⋏
      valLE (valFin (natVal pG qG) mG) (valAdd (entry TG kG) (valFin one CG)) ⋏
      valLE (valFin (natVal pZ qZ) mZ) (valAdd (entry TZ kZ) (valFin one CZ)) := by
  have nG := CyclotomicLine.norm_bound hpG uG dimG hCG capG vG hkG hjG bG cG
  have nZ := CyclotomicLine.norm_bound hpZ uZ dimZ hCZ capZ vZ hkZ hjZ bZ cZ
  exact .andI nG.andE₁ (.andI nZ.andE₁ (.andI nG.andE₂ nZ.andE₂))

/-- 9. Twist commutativity paired with mutual commutativity and periodicity. -/
theorem twist_commutes_and_periodic (p U m H D s s₀ d N K M C B R E F j W : PTm n)
    (c : Γ ⊢[PRAAx] commutes W U m)
    (large : Γ ⊢[PRAAx] le (CyclotomicTwists.level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R) :
    Γ ⊢[PRAAx]
      commutes (twist p U m H s R E) W m ⋏
      commutes (twist p U m H s R E) (twist p U m H s R F) m ⋏
      matEq (power (power (twist p U m H s R E) m j) m (pw p N)) (identityMat m) m m :=
  .andI (twist_commutes p H s R E c)
    (.andI (commute_twists p U m H s R E F) (periodic E j large z))

/-- 10. Twist multiplicativity paired with triviality at unit-exponent rows. -/
theorem twist_multiplicative_and_trivial (p U m H D s s₀ d N K M C B R E F G E₀ j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] le (CyclotomicTwists.level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (e : Γ ⊢[PRAAx] sumMod E F G (pw p N) s)
    (e₀ : Γ ⊢[PRAAx] unitVectorMod E₀ s (pw p N) one s) :
    Γ ⊢[PRAAx]
      matEq (power (twist p U m H s R G) m j)
        (matMul (power (twist p U m H s R E) m j) (power (twist p U m H s R F) m j) m m m) m m ⋏
      matEq (power (twist p U m H s R E₀) m j) (identityMat m) m m :=
  .andI (multiplicative j hp large z e) (CyclotomicTwists.trivial j hp large z e₀)

/-- 11. Twist nontriviality paired with the `generator_bound` distance-sum estimate. -/
theorem twist_nontrivial_and_generator_bound
    (p U m H D s s₀ d N K M C B R E G W j a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hs₀ : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (large : Γ ⊢[PRAAx] le (CyclotomicTwists.level p s₀ K M C B) N)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (e : Γ ⊢[PRAAx] unitVectorMod E s (pw p N) a i) (hi : Γ ⊢[PRAAx] lt i s)
    (g : Γ ⊢[PRAAx] witnesses s (pw p N) G W) (hW : Γ ⊢[PRAAx] le W s₀) :
    let A := twist p U m H s R E
    Γ ⊢[PRAAx]
      neg (matEq (power A m j) (identityMat m) m m) ⋏
      valLE (localValue p U m H (argument A m j)) (valFin one (CyclotomicTwists.denominator s₀ C)) ⋏
      valLE (distanceSum p U m H (images p U m H s R G W) W j) (CyclotomicTwists.half C) := by
  have nt := nontrivial hp u dim hs₀ hC large z hj b e hi
  exact .andI nt.andE₁ (.andI nt.andE₂ (generator_bound hp u dim hs₀ hC large z hj b g hW))

#print axioms horner_tableau_and_specialize
#print axioms line_total_and_error
#print axioms line_specialize_and_prepared_at
#print axioms line_prepare_and_row
#print axioms line_select_and_bounds
#print axioms line_select_generator_and_norm
#print axioms line_result_value_and_norm
#print axioms line_result_dual_norm_nonzero
#print axioms twist_commutes_and_periodic
#print axioms twist_multiplicative_and_trivial
#print axioms twist_nontrivial_and_generator_bound

end LeanProofs.IPRA.Analysis.CyclotomicLineAndHornerCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CyclotomicLineAndHornerCertificates
  (line_select_and_bounds line_select_generator_and_norm)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (toGramRates)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
  (auxiliary finalLevel)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
  (groupNorm polynomial)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists (targetSum)
open _root_.LeanProofs.IPRA.Analysis.Polynomials.Valuations.PrimePowerGauss (denom)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclicAction (difference)
open _root_.LeanProofs.IPRA.Analysis.RationalCyclotomicLattice (action generator)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound under)
open _root_.LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate (centralPolynomial)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. Direct `logBound` with both scalar nonvanishing proofs discharged by `CyclotomicLine.norm_bound`. -/
theorem direct_lineGroupNorm_log (a : CorrectedGramData n)
    (pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG : PTm n)
    (pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hpG : Δ ⊢[PRAAx] prime pG) (uG : Δ ⊢[PRAAx] action pG UG mG HG)
    (dimG : Δ ⊢[PRAAx] mG ≐ denom pG HG) (hCG : Δ ⊢[PRAAx] le one CG)
    (capG : Δ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (vG : Δ ⊢[PRAAx] CyclotomicLine.result pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG)
    (hkG : Δ ⊢[PRAAx] lt kG KG) (hjG : Δ ⊢[PRAAx] le one jG) (bG : Δ ⊢[PRAAx] le jG MG)
    (cG : Δ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference UG mG))
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed (groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime pZ) (uZ : Δ ⊢[PRAAx] action pZ UZ mZ HZ)
    (dimZ : Δ ⊢[PRAAx] mZ ≐ denom pZ HZ) (hCZ : Δ ⊢[PRAAx] le one CZ)
    (capZ : Δ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (vZ : Δ ⊢[PRAAx] CyclotomicLine.result pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ)
    (hkZ : Δ ⊢[PRAAx] lt kZ KZ) (hjZ : Δ ⊢[PRAAx] le one jZ) (bZ : Δ ⊢[PRAAx] le jZ MZ)
    (cZ : Δ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference UZ mZ))
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed (groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars qG qZ).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.constScalars_log_of_strict _ _ r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (CyclotomicLine.norm_bound hpG uG dimG hCG capG vG hkG hjG bG cG).andE₁
    (CyclotomicLine.norm_bound hpZ uZ dimZ hCZ capZ vZ hkZ hjZ bZ cZ).andE₁
    hD_rk hqG_cap hqZ_cap

/-- 13. Direct `logBound` combining `CyclotomicLine.norm_bound` with pure `under` log-sign bounds. -/
theorem direct_lineGroupNorm_log_of_logSign (a : CorrectedGramData n)
    (pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG : PTm n)
    (pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ : PTm n)
    (r P D T_lG T_lZ : PTm n) (a_G b_G a_Z b_Z : ZT n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hpG : Δ ⊢[PRAAx] prime pG) (uG : Δ ⊢[PRAAx] action pG UG mG HG)
    (dimG : Δ ⊢[PRAAx] mG ≐ denom pG HG) (hCG : Δ ⊢[PRAAx] le one CG)
    (capG : Δ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (vG : Δ ⊢[PRAAx] CyclotomicLine.result pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG)
    (hkG : Δ ⊢[PRAAx] lt kG KG) (hjG : Δ ⊢[PRAAx] le one jG) (bG : Δ ⊢[PRAAx] le jG MG)
    (cG : Δ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference UG mG))
    (hTG : Δ ⊢[PRAAx] le one T_lG)
    (hqG : Δ ⊢[PRAAx] under (zabs (numeratorOf (groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG)))
      (denominatorOf (groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG)) T_lG a_G)
    (hinvG : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).gammaDen
      (toGramRates b D (a.auxiliary r)).gammaNum T_lG b_G)
    (hsumG : Δ ⊢[PRAAx] zle (a_G + b_G) (ZT.ofNat zero))
    (hpZ : Δ ⊢[PRAAx] prime pZ) (uZ : Δ ⊢[PRAAx] action pZ UZ mZ HZ)
    (dimZ : Δ ⊢[PRAAx] mZ ≐ denom pZ HZ) (hCZ : Δ ⊢[PRAAx] le one CZ)
    (capZ : Δ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (vZ : Δ ⊢[PRAAx] CyclotomicLine.result pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ)
    (hkZ : Δ ⊢[PRAAx] lt kZ KZ) (hjZ : Δ ⊢[PRAAx] le one jZ) (bZ : Δ ⊢[PRAAx] le jZ MZ)
    (cZ : Δ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference UZ mZ))
    (hTZ : Δ ⊢[PRAAx] le one T_lZ)
    (hqZ : Δ ⊢[PRAAx] under (zabs (numeratorOf (groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ)))
      (denominatorOf (groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ)) T_lZ a_Z)
    (hinvZ : Δ ⊢[PRAAx] under (toGramRates b D (a.auxiliary r)).volumeDen
      (toGramRates b D (a.auxiliary r)).volumeNum T_lZ b_Z)
    (hsumZ : Δ ⊢[PRAAx] zle (a_Z + b_Z) (ZT.ofNat zero)) :
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars qG qZ).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.direct_logSign_log _ _ r P D T_lG T_lZ a_G b_G a_Z b_Z b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (CyclotomicLine.norm_bound hpG uG dimG hCG capG vG hkG hjG bG cG).andE₁
    (CyclotomicLine.norm_bound hpZ uZ dimZ hCZ capZ vZ hkZ hjZ bZ cZ).andE₁
    hD_rk hTG hqG hinvG hsumG hTZ hqZ hinvZ hsumZ

/-- 14. Direct `logBound` from `CyclotomicLine.systems` with automatic twist selection. -/
theorem direct_lineGroupNorm_log_of_systems (a : CorrectedGramData n)
    (pG UG mG HG DG TG sG s0G dG EG NG GG KG MG CG BG kG jG : PTm n)
    (pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ GZ KZ MZ CZ BZ kZ jZ : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hpG : Δ ⊢[PRAAx] prime pG) (uG : Δ ⊢[PRAAx] action pG UG mG HG)
    (dimG : Δ ⊢[PRAAx] mG ≐ denom pG HG) (hNG : Δ ⊢[PRAAx] le two NG)
    (hEG : Δ ⊢[PRAAx] le one EG) (hMG : Δ ⊢[PRAAx] le one MG) (hCG : Δ ⊢[PRAAx] le one CG)
    (hs0G : Δ ⊢[PRAAx] le one s0G) (hsG : Δ ⊢[PRAAx] le sG s0G)
    (largeG : Δ ⊢[PRAAx] le (finalLevel pG s0G KG MG CG BG) HG)
    (orderG : Δ ⊢[PRAAx] le (CyclotomicLine.auxiliary pG s0G CG BG) GG)
    (sysG : Δ ⊢[PRAAx] CyclotomicLine.systems pG UG mG HG DG TG sG s0G dG EG NG GG KG)
    (capG : Δ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (hkG : Δ ⊢[PRAAx] lt kG KG) (hjG : Δ ⊢[PRAAx] le one jG) (bG : Δ ⊢[PRAAx] le jG MG)
    (cG : Δ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference UG mG))
    (hqG_cap : Δ ⊢[PRAAx] bounded
      (embed (groupNorm pG UG mG HG (polynomial DG kG) sG dG
        (CyclotomicLine.selection pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG) jG))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime pZ) (uZ : Δ ⊢[PRAAx] action pZ UZ mZ HZ)
    (dimZ : Δ ⊢[PRAAx] mZ ≐ denom pZ HZ) (hNZ : Δ ⊢[PRAAx] le two NZ)
    (hEZ : Δ ⊢[PRAAx] le one EZ) (hMZ : Δ ⊢[PRAAx] le one MZ) (hCZ : Δ ⊢[PRAAx] le one CZ)
    (hs0Z : Δ ⊢[PRAAx] le one s0Z) (hsZ : Δ ⊢[PRAAx] le sZ s0Z)
    (largeZ : Δ ⊢[PRAAx] le (finalLevel pZ s0Z KZ MZ CZ BZ) HZ)
    (orderZ : Δ ⊢[PRAAx] le (CyclotomicLine.auxiliary pZ s0Z CZ BZ) GZ)
    (sysZ : Δ ⊢[PRAAx] CyclotomicLine.systems pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ GZ KZ)
    (capZ : Δ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (hkZ : Δ ⊢[PRAAx] lt kZ KZ) (hjZ : Δ ⊢[PRAAx] le one jZ) (bZ : Δ ⊢[PRAAx] le jZ MZ)
    (cZ : Δ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference UZ mZ))
    (hqZ_cap : Δ ⊢[PRAAx] bounded
      (embed (groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ
        (CyclotomicLine.selection pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ) jZ))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    let RG := CyclotomicLine.selection pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG
    let RZ := CyclotomicLine.selection pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars qG qZ).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.constScalars_log_of_strict _ _ r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (line_select_and_bounds pG UG mG HG DG TG sG s0G dG EG NG GG KG MG CG BG kG jG
      hpG uG dimG hNG hEG hMG hCG hs0G hsG largeG orderG sysG capG hkG hjG bG cG).andE₁
    (line_select_and_bounds pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ GZ KZ MZ CZ BZ kZ jZ
      hpZ uZ dimZ hNZ hEZ hMZ hCZ hs0Z hsZ largeZ orderZ sysZ capZ hkZ hjZ bZ cZ).andE₁
    hD_rk hqG_cap hqZ_cap

/-- 15. Direct `logBound` from generator `CyclotomicLine.systems` with automatic twist selection. -/
theorem direct_lineGroupNorm_log_of_generator (a : CorrectedGramData n)
    (pG mG HG DG TG sG s0G dG EG NG GG KG MG CG BG kG jG : PTm n)
    (pZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ GZ KZ MZ CZ BZ kZ jZ : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hpG : Δ ⊢[PRAAx] prime pG) (dimG : Δ ⊢[PRAAx] mG ≐ denom pG HG)
    (hNG : Δ ⊢[PRAAx] le two NG) (hEG : Δ ⊢[PRAAx] le one EG)
    (hMG : Δ ⊢[PRAAx] le one MG) (hCG : Δ ⊢[PRAAx] le one CG)
    (hs0G : Δ ⊢[PRAAx] le one s0G) (hsG : Δ ⊢[PRAAx] le sG s0G)
    (largeG : Δ ⊢[PRAAx] le (finalLevel pG s0G KG MG CG BG) HG)
    (orderG : Δ ⊢[PRAAx] le (finalLevel pG s0G KG MG CG BG) GG)
    (sysG : Δ ⊢[PRAAx] CyclotomicLine.systems pG (generator pG mG HG) mG HG DG TG sG s0G dG EG NG GG KG)
    (capG : Δ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (hkG : Δ ⊢[PRAAx] lt kG KG) (hjG : Δ ⊢[PRAAx] le one jG) (bG : Δ ⊢[PRAAx] le jG MG)
    (cG : Δ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference (generator pG mG HG) mG))
    (hqG_cap : Δ ⊢[PRAAx] bounded
      (embed (groupNorm pG (generator pG mG HG) mG HG (polynomial DG kG) sG dG
        (CyclotomicLine.selection pG (generator pG mG HG) mG HG DG TG sG s0G dG EG NG KG MG CG BG) jG))
      (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime pZ) (dimZ : Δ ⊢[PRAAx] mZ ≐ denom pZ HZ)
    (hNZ : Δ ⊢[PRAAx] le two NZ) (hEZ : Δ ⊢[PRAAx] le one EZ)
    (hMZ : Δ ⊢[PRAAx] le one MZ) (hCZ : Δ ⊢[PRAAx] le one CZ)
    (hs0Z : Δ ⊢[PRAAx] le one s0Z) (hsZ : Δ ⊢[PRAAx] le sZ s0Z)
    (largeZ : Δ ⊢[PRAAx] le (finalLevel pZ s0Z KZ MZ CZ BZ) HZ)
    (orderZ : Δ ⊢[PRAAx] le (finalLevel pZ s0Z KZ MZ CZ BZ) GZ)
    (sysZ : Δ ⊢[PRAAx] CyclotomicLine.systems pZ (generator pZ mZ HZ) mZ HZ DZ TZ sZ s0Z dZ EZ NZ GZ KZ)
    (capZ : Δ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (hkZ : Δ ⊢[PRAAx] lt kZ KZ) (hjZ : Δ ⊢[PRAAx] le one jZ) (bZ : Δ ⊢[PRAAx] le jZ MZ)
    (cZ : Δ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference (generator pZ mZ HZ) mZ))
    (hqZ_cap : Δ ⊢[PRAAx] bounded
      (embed (groupNorm pZ (generator pZ mZ HZ) mZ HZ (polynomial DZ kZ) sZ dZ
        (CyclotomicLine.selection pZ (generator pZ mZ HZ) mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ) jZ))
      (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen) :
    let UG := generator pG mG HG
    let UZ := generator pZ mZ HZ
    let RG := CyclotomicLine.selection pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG
    let RZ := CyclotomicLine.selection pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars qG qZ).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.constScalars_log_of_strict _ _ r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (line_select_generator_and_norm pG mG HG DG TG sG s0G dG EG NG GG KG MG CG BG kG jG
      hpG dimG hNG hEG hMG hCG hs0G hsG largeG orderG sysG capG hkG hjG bG cG).andE₁
    (line_select_generator_and_norm pZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ GZ KZ MZ CZ BZ kZ jZ
      hpZ dimZ hNZ hEZ hMZ hCZ hs0Z hsZ largeZ orderZ sysZ capZ hkZ hjZ bZ cZ).andE₁
    hD_rk hqG_cap hqZ_cap

/-- 16. Direct `logBound` for scaled split-buffer tables with `CyclotomicLine.norm_bound`. -/
theorem lineGroupNormScaledSplit_log (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G_aux : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG : PTm n)
    (pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).D)
    (hpG : Δ ⊢[PRAAx] prime pG) (uG : Δ ⊢[PRAAx] action pG UG mG HG)
    (dimG : Δ ⊢[PRAAx] mG ≐ denom pG HG) (hCG : Δ ⊢[PRAAx] le one CG)
    (capG : Δ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (vG : Δ ⊢[PRAAx] CyclotomicLine.result pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG)
    (hkG : Δ ⊢[PRAAx] lt kG KG) (hjG : Δ ⊢[PRAAx] le one jG) (bG : Δ ⊢[PRAAx] le jG MG)
    (cG : Δ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference UG mG))
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed (groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime pZ) (uZ : Δ ⊢[PRAAx] action pZ UZ mZ HZ)
    (dimZ : Δ ⊢[PRAAx] mZ ≐ denom pZ HZ) (hCZ : Δ ⊢[PRAAx] le one CZ)
    (capZ : Δ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (vZ : Δ ⊢[PRAAx] CyclotomicLine.result pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ)
    (hkZ : Δ ⊢[PRAAx] lt kZ KZ) (hjZ : Δ ⊢[PRAAx] le one jZ) (bZ : Δ ⊢[PRAAx] le jZ MZ)
    (cZ : Δ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference UZ mZ))
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed (groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ))
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Δ ⊢[PRAAx] logBound ((fm.withConstantScalars qG qZ).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_lineGroupNorm_log
    pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG
    pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk
    hpG uG dimG hCG capG vG hkG hjG bG cG hqG_cap
    hpZ uZ dimZ hCZ capZ vZ hkZ hjZ bZ cZ hqZ_cap

/-- 17. Direct `logBound` for binary-addressed tables with `CyclotomicLine.norm_bound`. -/
theorem lineGroupNormBinaryAddressed_log (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G_aux : PTm n)
    (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG : PTm n)
    (pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ : PTm n)
    (r P D : PTm n) (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).fullRankOf
      (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).D)
    (hpG : Δ ⊢[PRAAx] prime pG) (uG : Δ ⊢[PRAAx] action pG UG mG HG)
    (dimG : Δ ⊢[PRAAx] mG ≐ denom pG HG) (hCG : Δ ⊢[PRAAx] le one CG)
    (capG : Δ ⊢[PRAAx] valLE (targetSum TG KG) (valFin BG one))
    (vG : Δ ⊢[PRAAx] CyclotomicLine.result pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG)
    (hkG : Δ ⊢[PRAAx] lt kG KG) (hjG : Δ ⊢[PRAAx] le one jG) (bG : Δ ⊢[PRAAx] le jG MG)
    (cG : Δ ⊢[PRAAx] centralPolynomial mG (polynomial DG kG) dG (difference UG mG))
    (hqG_cap : Δ ⊢[PRAAx] bounded (embed (groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG))
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
    (hpZ : Δ ⊢[PRAAx] prime pZ) (uZ : Δ ⊢[PRAAx] action pZ UZ mZ HZ)
    (dimZ : Δ ⊢[PRAAx] mZ ≐ denom pZ HZ) (hCZ : Δ ⊢[PRAAx] le one CZ)
    (capZ : Δ ⊢[PRAAx] valLE (targetSum TZ KZ) (valFin BZ one))
    (vZ : Δ ⊢[PRAAx] CyclotomicLine.result pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ)
    (hkZ : Δ ⊢[PRAAx] lt kZ KZ) (hjZ : Δ ⊢[PRAAx] le one jZ) (bZ : Δ ⊢[PRAAx] le jZ MZ)
    (cZ : Δ ⊢[PRAAx] centralPolynomial mZ (polynomial DZ kZ) dZ (difference UZ mZ))
    (hqZ_cap : Δ ⊢[PRAAx] bounded (embed (groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ))
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    let qG := groupNorm pG UG mG HG (polynomial DG kG) sG dG RG jG
    let qZ := groupNorm pZ UZ mZ HZ (polynomial DZ kZ) sZ dZ RZ jZ
    Δ ⊢[PRAAx] logBound ((fm.withConstantScalars qG qZ).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.lineGroupNormScaledSplit_log B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    pG UG mG HG DG TG sG s0G dG EG NG KG MG CG BG RG kG jG
    pZ UZ mZ HZ DZ TZ sZ s0Z dZ EZ NZ KZ MZ CZ BZ RZ kZ jZ
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hD_rk
    hpG uG dimG hCG capG vG hkG hjG bG cG hqG_cap
    hpZ uZ dimZ hCZ capZ vZ hkZ hjZ bZ cZ hqZ_cap

#print axioms direct_lineGroupNorm_log
#print axioms direct_lineGroupNorm_log_of_logSign
#print axioms direct_lineGroupNorm_log_of_systems
#print axioms direct_lineGroupNorm_log_of_generator
#print axioms lineGroupNormScaledSplit_log
#print axioms lineGroupNormBinaryAddressed_log

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
