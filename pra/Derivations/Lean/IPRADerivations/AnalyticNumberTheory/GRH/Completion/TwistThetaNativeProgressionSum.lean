import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeProgression

/-! Bound a full progression by translating the prime-character prefix
estimate. Neither the starting residue nor the length enters the bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeProgressionSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum sum_canonical sum_multiply)
open GaussianRationalFubini (column)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_difference_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaNativeProgression
open TwistThetaPrimePrefixRadius (characterBody character_at character_prefix_bound prime_squarefree radius)
open TwistThetaResidueClasses (latticeBody lattice_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_window (d h K : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] bounded (sum (offB characterBody) K (pairT h d)) (two*radius d) one := by
  have free := prime_squarefree d hd
  have endSum := character_prefix_bound (h+K) d hd.andE₁ odd free
  have startSum := character_prefix_bound h d hd.andE₁ odd free
  have read := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) characterBody h K d)
    (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  exact bound_congr read (by ipra_ring) (.eqRefl _) (bounded_difference_one endSum startSum)

theorem column_eq (q o d c r h K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (offset : Γ ⊢[PRAAx] rem (q*succ h) d ≐ rem (succ r) d) :
    Γ ⊢[PRAAx] column (latticeBody body) r K (pairT q (data q o d c)) ≐
      qmul (factor q o d c r) (sum (offB characterBody) K (pairT h d)) := by
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  unfold column
  ipra_qsum_congr [_hi] with [hq, hd, odd, offset]
    using [subst_data, subst_factor, AnalyticNumberTheory.Fermat.subst_prime, par, rem, subst_ap2]
  ipra_scope i sh Δ shifting [q, o, d, c, r, h]
  rw [character_at]
  exact (lattice_at body q' i r' (data q' o' d' c')).eqTrans
    (progression_at q' o' d' c' r' h' i hq hd odd offset)

theorem column_bound (q o d c r K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] bounded (column (latticeBody body) r K (pairT q (data q o d c))) (num 4*radius d) one := by
  let h := start q d r
  have read := column_eq q o d c r h K hq hd odd (start_spec q d r hd.andE₁ cop)
  exact bound_congr read.eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_product_one (factor_bound q o d c r hq ho late) (prime_window d h K hd odd))

#print axioms column_eq
#print axioms column_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeProgressionSum
