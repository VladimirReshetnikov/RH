import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsNodes

/-!
# The centred prime remainder depends only on the values of its source fields

The denominator and the two signed numerators of the centred smoothed prime remainder
(`PrimeRemainderHarmonicBound.remainderDen`, `remainderPos`, `remainderNeg`) of a source
`h : SmoothingData` at an input `y` are built from the five values

  `twist(y)`, `modulus(y)`, `cutoff(y)`, `mesh(y)`, `horizon(y)`

of the field programs of `h`, and from the centre terms. This module derives, for arbitrary terms in
an arbitrary context, that two sources `h`, `h'` at two inputs `y`, `y'` with provably equal field
values have provably equal remainders:

* `smoothed_body_congr`, `smoothed_numerator_congr`: the summand and the smoothed prime sum;
* `remainder_den_congr`, `remainder_pos_congr`, `remainder_neg_congr`: the three remainder terms;
* `near_power_congr`: the near power bound `NearRowsNodes.nearPower` transfers along equal field
  values, equal cutoff and exponent terms and equal centres;
* `near_power_at_cutoff`: the bound for the record `{data with cutoff := κ}` at the input `x` is the
  bound for `atCutoff data` at the packed input `(κ(x), x)`, which is the form read by
  `PrimeRemainderDyadicLaplaceQuadrature.nearAt`.

These are congruences only. Nothing here compares remainders whose meshes, horizons or centres have
different values: that needs a quantitative estimate, see `NearRowsCofinal`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCongruence

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open NearRowsNodes (nearPower)
open PrimeRemainderHarmonicBound
  (SmoothingData logNum remainderDen remainderNeg remainderPos smoothedBody smoothedNumerator
    smoothed_body_formula twistedResidue)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The summand of the smoothed prime sum at equal field values. -/
theorem smoothed_body_congr (h h' : SmoothingData) (j y y' : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt h.twist y ≐ scalarAt h'.twist y')
    (hq : Γ ⊢[PRAAx] scalarAt h.modulus y ≐ scalarAt h'.modulus y')
    (hN : Γ ⊢[PRAAx] scalarAt h.cutoff y ≐ scalarAt h'.cutoff y')
    (hM : Γ ⊢[PRAAx] scalarAt h.mesh y ≐ scalarAt h'.mesh y')
    (hH : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt h'.horizon y') :
    Γ ⊢[PRAAx] inst2 (smoothedBody h) j y ≐ inst2 (smoothedBody h') j y' := by
  rw [smoothed_body_formula h j y,smoothed_body_formula h' j y']
  have residue : Γ ⊢[PRAAx] twistedResidue (scalarAt h.twist y) (scalarAt h.modulus y) j ≐
      twistedResidue (scalarAt h'.twist y') (scalarAt h'.modulus y') j := by
    ipra_congr (twistedResidue (var 0) (var 1) (var 2) : PTm 3) with [hd,hq,.eqRefl j]
      using [twistedResidue, subst_eqb, subst_inst2, subst_ap2, PTm.subst_add, PTm.subst_monus,
        PTm.subst_succ, PTm.subst_zero]
  have tk : Γ ⊢[PRAAx] fact (scalarAt h.horizon y) ≐ fact (scalarAt h'.horizon y') :=
    congrAp2 factF hH (.eqRefl zero)
  have coeff : Γ ⊢[PRAAx] Lam wt j (pairT (scalarAt h.mesh y) (fact (scalarAt h.horizon y))) ≐
      Lam wt j (pairT (scalarAt h'.mesh y') (fact (scalarAt h'.horizon y'))) :=
    congrAp2 (sumF _) (.eqRefl (succ j)) (congrPairT (.eqRefl j) (congrPairT hM tk))
  have fac : Γ ⊢[PRAAx] fact (scalarAt h.cutoff y) ≐ fact (scalarAt h'.cutoff y') :=
    congrAp2 factF hN (.eqRefl zero)
  exact congrMul (congrMul residue coeff) (congrMonus (congrMul hN (congrAp2 quoF fac (.eqRefl j))) fac)

/-- The smoothed prime sum at equal field values. -/
theorem smoothed_numerator_congr (h h' : SmoothingData) (y y' : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt h.twist y ≐ scalarAt h'.twist y')
    (hq : Γ ⊢[PRAAx] scalarAt h.modulus y ≐ scalarAt h'.modulus y')
    (hN : Γ ⊢[PRAAx] scalarAt h.cutoff y ≐ scalarAt h'.cutoff y')
    (hM : Γ ⊢[PRAAx] scalarAt h.mesh y ≐ scalarAt h'.mesh y')
    (hH : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt h'.horizon y') :
    Γ ⊢[PRAAx] smoothedNumerator h y ≐ smoothedNumerator h' y' := by
  let K := succ (scalarAt h'.cutoff y')
  have bound : Γ ⊢[PRAAx] ap2 (sumF (smoothedBody h)) (succ (scalarAt h.cutoff y)) y ≐
      ap2 (sumF (smoothedBody h)) K y := congrAp2 (sumF _) (congrSucc hN) (.eqRefl y)
  have lift {a b : PTm 1} (e : Γ ⊢[PRAAx] scalarAt a y ≐ scalarAt b y') :
      (lt (var 0) (Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
        scalarAt a (Syn.shift y) ≐ scalarAt b (Syn.shift y') := by
    have s : Γ.map Fm.shift ⊢[PRAAx] scalarAt a (Syn.shift y) ≐ scalarAt b (Syn.shift y') := by
      simpa only [Fm.shift,Syn.shift,Fm.subst_eq,subst_scalarAt] using e.shift
    exact s.wk
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      (inst2 (smoothedBody h) (var 0) (Syn.shift y) ≐ inst2 (smoothedBody h') (var 0) (Syn.shift y'))) :=
    .allI (.impI (smoothed_body_congr h h' (var 0) (Syn.shift y) (Syn.shift y')
      (lift hd) (lift hq) (lift hN) (lift hM) (lift hH)))
  exact bound.eqTrans (sum_congr_bounded (smoothedBody h) (smoothedBody h') y y' K rows)

/-- The remainder denominator at equal field values. -/
theorem remainder_den_congr (h h' : SmoothingData) (y y' : PTm n)
    (hq : Γ ⊢[PRAAx] scalarAt h.modulus y ≐ scalarAt h'.modulus y')
    (hN : Γ ⊢[PRAAx] scalarAt h.cutoff y ≐ scalarAt h'.cutoff y')
    (hH : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt h'.horizon y') :
    Γ ⊢[PRAAx] remainderDen h y ≐ remainderDen h' y' := by
  show Γ ⊢[PRAAx] phi (scalarAt h.modulus y)*scalarAt h.cutoff y*fact (scalarAt h.cutoff y)*
      fact (scalarAt h.horizon y) ≐
    phi (scalarAt h'.modulus y')*scalarAt h'.cutoff y'*fact (scalarAt h'.cutoff y')*
      fact (scalarAt h'.horizon y')
  exact congrMul (congrMul (congrMul (congrAp2 (sumF totBody) hq hq) hN)
    (congrAp2 factF hN (.eqRefl zero))) (congrAp2 factF hH (.eqRefl zero))

/-- The positive remainder numerator at equal field values and equal negative centre parts. -/
theorem remainder_pos_congr (h h' : SmoothingData) (y y' c c' : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt h.twist y ≐ scalarAt h'.twist y')
    (hq : Γ ⊢[PRAAx] scalarAt h.modulus y ≐ scalarAt h'.modulus y')
    (hN : Γ ⊢[PRAAx] scalarAt h.cutoff y ≐ scalarAt h'.cutoff y')
    (hM : Γ ⊢[PRAAx] scalarAt h.mesh y ≐ scalarAt h'.mesh y')
    (hH : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt h'.horizon y')
    (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] remainderPos h y c ≐ remainderPos h' y' c' := by
  have sum := smoothed_numerator_congr h h' y y' hd hq hN hM hH
  show Γ ⊢[PRAAx] phi (scalarAt h.modulus y)*
      (smoothedNumerator h y+scalarAt h.cutoff y*fact (scalarAt h.cutoff y)*c) ≐
    phi (scalarAt h'.modulus y')*
      (smoothedNumerator h' y'+scalarAt h'.cutoff y'*fact (scalarAt h'.cutoff y')*c')
  exact congrMul (congrAp2 (sumF totBody) hq hq)
    (congrAdd sum (congrMul (congrMul hN (congrAp2 factF hN (.eqRefl zero))) hc))

/-- The negative remainder numerator at equal field values and equal positive centre parts. -/
theorem remainder_neg_congr (h h' : SmoothingData) (y y' c c' : PTm n)
    (hq : Γ ⊢[PRAAx] scalarAt h.modulus y ≐ scalarAt h'.modulus y')
    (hN : Γ ⊢[PRAAx] scalarAt h.cutoff y ≐ scalarAt h'.cutoff y')
    (hM : Γ ⊢[PRAAx] scalarAt h.mesh y ≐ scalarAt h'.mesh y')
    (hH : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt h'.horizon y')
    (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] remainderNeg h y c ≐ remainderNeg h' y' c' := by
  have facH : Γ ⊢[PRAAx] fact (scalarAt h.horizon y) ≐ fact (scalarAt h'.horizon y') :=
    congrAp2 factF hH (.eqRefl zero)
  have log : Γ ⊢[PRAAx]
      logNum (scalarAt h.mesh y) (fact (scalarAt h.horizon y)) (scalarAt h.cutoff y) ≐
      logNum (scalarAt h'.mesh y') (fact (scalarAt h'.horizon y')) (scalarAt h'.cutoff y') :=
    congrMonus (congrAp2 (sumF hB) (congrMul hM hN) facH) (congrAp2 (sumF hB) hM facH)
  show Γ ⊢[PRAAx] scalarAt h.cutoff y*fact (scalarAt h.cutoff y)*
      (logNum (scalarAt h.mesh y) (fact (scalarAt h.horizon y)) (scalarAt h.cutoff y)+
        phi (scalarAt h.modulus y)*c) ≐
    scalarAt h'.cutoff y'*fact (scalarAt h'.cutoff y')*
      (logNum (scalarAt h'.mesh y') (fact (scalarAt h'.horizon y')) (scalarAt h'.cutoff y')+
        phi (scalarAt h'.modulus y')*c')
  exact congrMul (congrMul hN (congrAp2 factF hN (.eqRefl zero)))
    (congrAdd log (congrMul (congrAp2 (sumF totBody) hq hq) hc))

/-- **Congruence of the near power bound.** Two sources with equal field values at their inputs,
with equal cutoff terms, exponents and centres, satisfy the same near power bound. -/
theorem near_power_congr (h h' : SmoothingData) (k k' t t' y y' c c' d d' : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt h.twist y ≐ scalarAt h'.twist y')
    (hq : Γ ⊢[PRAAx] scalarAt h.modulus y ≐ scalarAt h'.modulus y')
    (hN : Γ ⊢[PRAAx] scalarAt h.cutoff y ≐ scalarAt h'.cutoff y')
    (hM : Γ ⊢[PRAAx] scalarAt h.mesh y ≐ scalarAt h'.mesh y')
    (hH : Γ ⊢[PRAAx] scalarAt h.horizon y ≐ scalarAt h'.horizon y')
    (hk : Γ ⊢[PRAAx] k ≐ k') (ht : Γ ⊢[PRAAx] t ≐ t')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hp : Γ ⊢[PRAAx] d ≐ d')
    (b : Γ ⊢[PRAAx] nearPower h k t y c d) : Γ ⊢[PRAAx] nearPower h' k' t' y' c' d' := by
  have den := remainder_den_congr h h' y y' hq hN hH
  have pos := remainder_pos_congr h h' y y' c c' hd hq hN hM hH hc
  have neg := remainder_neg_congr h h' y y' d d' hq hN hM hH hp
  have twice : Γ ⊢[PRAAx] two*t ≐ two*t' := congrMul (.eqRefl two) ht
  exact le_congr (congrMul (congrAp2 powF ht hk) (congrAp2 powF twice (congrMonus pos neg)))
    (congrMul (congrAp2 powF twice den) hk) b

/-- **The record form and the packed form of one cutoff.** For a cutoff program `κ` of the datum,
the near power bound of `{data with cutoff := κ}` at the datum `x` gives the bound of
`atCutoff data` at the packed input `(κ(x), x)`. -/
theorem near_power_at_cutoff (data : SmoothingData) (κ : PTm 1) (t x c d : PTm n)
    (b : Γ ⊢[PRAAx] nearPower { data with cutoff := κ } (scalarAt κ x) t x c d) :
    Γ ⊢[PRAAx] nearPower (atCutoff data) (scalarAt κ x) t (pairT (scalarAt κ x) x) c d :=
  near_power_congr { data with cutoff := κ } (atCutoff data) (scalarAt κ x) (scalarAt κ x) t t x
    (pairT (scalarAt κ x) x) c c d d
    (at_cutoff_field data.twist (scalarAt κ x) x).eqSymm
    (at_cutoff_field data.modulus (scalarAt κ x) x).eqSymm
    (at_cutoff_value data (scalarAt κ x) x).eqSymm
    (at_cutoff_field data.mesh (scalarAt κ x) x).eqSymm
    (at_cutoff_field data.horizon (scalarAt κ x) x).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) b

/-- The converse reading: the packed form gives the record form. -/
theorem near_power_of_cutoff (data : SmoothingData) (κ : PTm 1) (t x c d : PTm n)
    (b : Γ ⊢[PRAAx] nearPower (atCutoff data) (scalarAt κ x) t (pairT (scalarAt κ x) x) c d) :
    Γ ⊢[PRAAx] nearPower { data with cutoff := κ } (scalarAt κ x) t x c d :=
  near_power_congr (atCutoff data) { data with cutoff := κ } (scalarAt κ x) (scalarAt κ x) t t
    (pairT (scalarAt κ x) x) x c c d d
    (at_cutoff_field data.twist (scalarAt κ x) x)
    (at_cutoff_field data.modulus (scalarAt κ x) x)
    (at_cutoff_value data (scalarAt κ x) x)
    (at_cutoff_field data.mesh (scalarAt κ x) x)
    (at_cutoff_field data.horizon (scalarAt κ x) x)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) b

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsCongruence
