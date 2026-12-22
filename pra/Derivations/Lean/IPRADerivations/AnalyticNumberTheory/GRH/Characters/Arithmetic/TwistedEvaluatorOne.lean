import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.DyadicCharacterWindows
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharEvaluatorOne
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedReciprocalMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistTail

/-!
# The compiled twisted quadratic evaluator at one

The principal-twist table has the same signed reading as the real
character at the product modulus. For each `L > ⌊d/2⌋ · φ(Q)` and `N ≥ 4L²` the
reciprocal margin survives with error at most `N / 2^K` at precision `K`.
The fixed observation therefore has margin `23/(64q)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The actual principal evaluation of the compiled twisted table at one. -/
def twistedOneTable (N d Q K : PTm k) : ZT k :=
  let y := twPar N Q (oneWeightParam K) d
  ⟨evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q y Q,
    evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q y Q⟩

private theorem twist_series_matches (κ χ : PTm 2) {d Q : PTm k} (N K : PTm k)
    (hd : Γ ⊢[PRAAx] le one d) (hQ : Γ ⊢[PRAAx] le one Q)
    (hu : Γ ⊢[PRAAx] charCarriesUnits χ (d * Q) (quadTwistPar d Q))
    (read : ∀ {j : Nat} {Δ : List (Fm PTm j)} (i y d' Q' : PTm j), (Δ ⊢[PRAAx] le one Q') →
      (Δ ⊢[PRAAx] inst2 (tabMassB (twWB rwG κ)) i (pairT Q' (pairT y (pairT d' d'))) ≐
        inst2 rwG (succ i) y * inst2 χ (succ i) (quadTwistPar d' Q')))
    (periodic : ∀ {j : Nat} {Δ : List (Fm PTm j)} {d' Q' : PTm j},
      (Δ ⊢[PRAAx] le one d') → (Δ ⊢[PRAAx] le one Q') → ∀ n : PTm j,
      (Δ ⊢[PRAAx] inst2 χ (rem n (d' * Q')) (quadTwistPar d' Q') ≐ inst2 χ n (quadTwistPar d' Q'))) :
    Γ ⊢[PRAAx] ap2 (sumF (tabMassB (twWB rwG κ))) N (pairT Q (pairT (oneWeightParam K) (pairT d d))) ≐
      ap2 (sumF (tabSerB rwG χ)) N (pairT (d * Q) (pairT (oneWeightParam K) (quadTwistPar d Q))) := by
  refine sum_congr_bounded _ _ _ _ N (.allI (.impI ?_))
  let C := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let i : PTm (k + 1) := var 0
  let d' := Syn.shift d
  let Q' := Syn.shift Q
  let q' := d' * Q'
  let t' := quadTwistPar d' Q'
  let K' := Syn.shift K
  have h1 : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  simp only [oneWeightParam, shift_pairT, rcc_shift_mul, h1]
  have hd' : C ⊢[PRAAx] le one d' := (Order.shift_one_le hd).wk
  have hQ' : C ⊢[PRAAx] le one Q' := (Order.shift_one_le hQ).wk
  have hq' : C ⊢[PRAAx] le one q' := rcc_one_le_mod hd' hQ' (.eqRefl _)
  have hu' : C ⊢[PRAAx] charCarriesUnits χ q' t' := by
    simpa only [rcc_shift_mul, mzb_sh_par] using
      (shift_char_carries_units χ hu).wk (ψ := lt (var 0) (Syn.shift N))
  have e := (perB_at (Γ := C) χ (succ i) q' t').eqTrans (periodic hd' hQ' (succ i))
  exact (read i (oneWeightParam K') d' Q' hQ').eqTrans
    ((congrMul (rwG_at K' one one (succ i)) e.eqSymm).eqTrans
      ((mul_comm _ _).eqTrans (real_one_table_series_at χ hq' hu' i K').eqSymm))

/-- Read both actual twisted table parts as the real-character evaluator at
the product modulus. -/
theorem twisted_one_table_parts {d Q : PTm k} (N K : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := twistedOneTable N d Q K
    let V := realOneTable quadTwistP quadTwistM N (d * Q) K (quadTwistPar d Q)
    Γ ⊢[PRAAx] (U.pos ≐ V.pos) ⋏ (U.neg ≐ V.neg) := by
  have hd' := rcc_prime_one_le hd
  have hq := rcc_one_le_mod hd' hQ (.eqRefl (d * Q))
  let y := oneWeightParam K
  have eP := tw_eval_principal_pos rwG (N := N) (d := d) (y := y) hQ
  have eM := tw_eval_principal_neg rwG (N := N) (d := d) (y := y) hQ
  have e := tab_eval rwG quadTwistP quadTwistM (N := N) (y := y) (t := quadTwistPar d Q) hq
  have p := twist_series_matches quadP quadTwistP N K hd' hQ (twist_unit_factorP hd hQ)
    (fun i z d' _ hh => tw_series_twistP rwG i z d' hh) ttl_twistP_rem
  have m := twist_series_matches quadM quadTwistM N K hd' hQ (twist_unit_factorM hd hQ)
    (fun i z d' _ hh => tw_series_twistM rwG i z d' hh) ttl_twistM_rem
  exact .andI (eP.eqTrans (p.eqTrans e.andE₁.eqSymm)) (eM.eqTrans (m.eqTrans e.andE₂.eqSymm))

/-- Each sign occurs fewer than `L` times per period. After division
by `8L · 2^K`, this gives the lower bound `3/(8L) − N/2^K`. -/
theorem twisted_one_table_margin_with_rounding_of_count {d Q L N : PTm k} (K : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hL : Γ ⊢[PRAAx] le (succ (half d * Totient.phi Q)) L)
    (hN : Γ ⊢[PRAAx] le (num 4 * (L * L)) N) :
    let V := twistedOneTable N d Q K
    Γ ⊢[PRAAx] le (num 3 * pw two K + num 8 * L * V.neg) (num 8 * L * V.pos + num 8 * L * N) := by
  intro V
  let q := d * Q
  let t := quadTwistPar d Q
  let T := (reciprocalCharacter quadTwistP quadTwistM).sum N (pairT N (pairT q t))
  let U := realOneTable quadTwistP quadTwistM N q K t
  have hq := rcc_one_le_mod (rcc_prime_one_le hd) hQ (.eqRefl q)
  have h := transfer_margin_with_rounding (num 3) (num 8 * L) (fact N) (pw two K) N T U
    (Primes.fact_pos N) (twisted_finite_reciprocal_margin_of_count hd ho hQ hc hL hN)
    (real_one_table_rounding quadTwistP quadTwistM (N := N) (K := K) hq (twist_bound hd hQ)
      (twist_unit_factorP hd hQ) (twist_unit_factorM hd hQ))
  have e := twisted_one_table_parts N K hd hQ
  exact le_congr (congrAdd (.eqRefl _) (congrMul (.eqRefl _) e.andE₂.eqSymm))
    (congrAdd (congrMul (.eqRefl _) e.andE₁.eqSymm) (.eqRefl _)) h

/-- Specialize the finite rounding estimate to the full modulus. -/
theorem twisted_one_table_margin_with_rounding {d Q N : PTm k} (K : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hN : Γ ⊢[PRAAx] le (num 4 * ((d * Q) * (d * Q))) N) :
    let q := d * Q
    let V := twistedOneTable N d Q K
    Γ ⊢[PRAAx] le (num 3 * pw two K + num 8 * q * V.neg) (num 8 * q * V.pos + num 8 * q * N) :=
  twisted_one_table_margin_with_rounding_of_count K hd ho hQ hc (twist_period_succ_le hd.andE₁ hQ) hN

/-- The signed value of the compiled principal-twisted table at the fixed Z1
cutoff is at least (23/(64q)), with (q=dQ). -/
theorem twisted_one_table_margin {d Q : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let q := d * Q
    let K := realOnePrecision q
    let U := twistedOneTable (realOneCutoff q) d Q K
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) := by
  intro q K U
  have h := twisted_one_table_margin_with_rounding K hd ho hQ hc (real_one_cutoff_ge q)
  have p := real_one_precision q (rcc_one_le_mod (rcc_prime_one_le hd) hQ (.eqRefl q))
  exact reciprocal_margin_after_rounding U h p

/-- At any common precision, later tables differ by at most `1/(128q)`. -/
theorem twisted_one_table_tail_count (K : PTm k) {d Q M : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q K
    Γ ⊢[PRAAx] le (num 128 * q * absd (V.pos + U.neg) (V.neg + U.pos)) (pw two K) := by
  intro q U V
  have cut : Γ ⊢[PRAAx] realOneCutoff q ≐ q * (num 64 * q) := by
    dsimp only [realOneCutoff]
    ipra_ring
  exact le_congr (congrMul (by ipra_ring) (.eqRefl _)) (.eqRefl _)
    (dyadic_count_tail_at_one (twist_period_mass d Q) cut (twist_eval_cauchy_count hd ho hQ hc K one one hM))

/-- The original tail allowance at the fixed precision. -/
theorem twisted_one_table_tail {d Q M : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q K
    Γ ⊢[PRAAx] le (num 64 * q * absd (V.pos + U.neg) (V.neg + U.pos)) (two * pw two K) := by
  intro q K U V
  have h : Γ ⊢[PRAAx] le (num 64) (num 128) := by ipra_le 64
  exact le_trans (mul_le_mul_right _ (mul_le_mul_right q h))
    (le_trans (twisted_one_table_tail_count K hd ho hQ hc hM) (by ipra_le 𝔞 (pw two K)))

/-- Subtracting the full Z1 enclosure radius (5/(64q)) from the actual
rounded table leaves at least (18/(64q)). -/
theorem twisted_one_enclosure_margin {d Q : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let q := d * Q
    let K := realOnePrecision q
    let D := pw two K
    let U := twistedOneTable (realOneCutoff q) d Q K
    Γ ⊢[PRAAx] le (num 18 * D + num 5 * D + num 64 * q * U.neg) (num 64 * q * U.pos) :=
  le_congr (by ipra_ring) (.eqRefl _) (twisted_one_table_margin hd ho hQ hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
