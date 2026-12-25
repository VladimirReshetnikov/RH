import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeKernelSelection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ImaginaryGenusTwoWayDichotomy

/-! # Unconditional Frobenius-splitting, geometric-shell, and exponent-2 Euler bounds for `ℤ[i] ⊗ ℤ[√(-d)]` (`d = 4c + 1`)

Combines `ImaginaryGenusTwoWayDichotomy` (`ede992493`), `ClassTablePrimeKernelSelection`,
and `MaximalOrderTagUpper` outside `GRH/` with zero `GRH/` direct or transitive imports:

1. **Section 1 (Degree-1 Frobenius splitting on `ℤ[i] ⊗ ℤ[√(-d)]`)**:
   - `imaginaryGenus_negSquareWitness_one`: lifts `pureQuadratic_negSquareWitness one` via
     `NegSquareWitness.tensorLeft`.
   - `imaginaryGenus_negSquareWitness_d`: lifts `pureQuadratic_negSquareWitness d` via
     `NegSquareWitness.tensorRight`.
   - `imaginaryGenus_degreeOne_frob_split`: at every degree-1 prime kernel of
     `(imaginaryGenusOrderProgram d).enlarged` over prime `m > d` (`prime d`, `d = 4c + 1`),
     both `m ≡ 1 (mod 4)` and `rb d m = 1` hold unconditionally.

2. **Section 2 (Matched exponent-4 `natEulerTable` lower bound & geometric-shell bound at `q = 4`)**:
   - `imaginaryGenus_quadSplit_four_natEuler_lower`: matches the exact exponent
     `two * two = two * φ(4)` of `quadSplitPrime_weight_mertens_upper`.
   - `imaginaryGenus_quadSplit_four_geomShell_le_layers`: instantiates
     `quadTwist_geomShell_of_frobSplitting` at `q = 4` using `ℤ[i]` (`B_H = 1`) and
     `ℤ[i] ⊗ ℤ[√(-d)]` (`B_S = d`).

3. **Section 3 (Class-number-independent exponent-2 `euler_tags` upper bound on `ℤ[√(-d)]`)**:
   - `imaginaryGenus_residueOrbit_tagLaws`: unconditional `TagLaws` for the joint
     `modFourTag × orbitReader` image via `ClassImage.ProductCongruence.laws`.
   - `imaginaryGenus_euler_tags_two`: combines `OrderProgram.euler_tags`,
     `ordered_product_tags`, and `imaginaryGenus_residueOrbit_card_eq` to obtain the
     class-number-independent exponent-`two` upper bound on `upperTable`. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (low)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (phi_four)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow (layer layerInput)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (mod4_parities)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (rb_of_sign_zero)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight)

-- ============================================================================
-- Section 1: Degree-1 Frobenius splitting on `ℤ[i] ⊗ ℤ[√(-d)]` (`d = 4c + 1`)
-- ============================================================================

section ImaginaryGenusFrobSplitting

private theorem pw_two_two_se {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] pw two (succ (succ zero)) ≐ two * two :=
  (pw_succ two (succ zero)).eqTrans
    (congrMul ((pw_succ two zero).eqTrans
      ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))) (.eqRefl two))

private theorem phi_four_eq_two_se {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] Totient.phi (two * two) ≐ two := by
  have h4eq : Γ ⊢[PRAAx] two * two ≐ PhiTwo.four := by ipra_ring
  exact (congrAp2 (sumF Totient.totBody) h4eq h4eq).eqTrans phi_four

private theorem rem_one_four_se {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] rem (one : PTm n) (two * two) ≐ one :=
  (Division.div_mod_of_lt (Common.pos_of_one_le pos_four_ig)
    (le_of_eq_add (d := two) (by ipra_ring))).andE₂

/-- Lift `pureQuadratic_negSquareWitness one` via `NegSquareWitness.tensorLeft` to
`imaginaryGenusTraceOrder d` (`i² + e = 0`). -/
theorem imaginaryGenus_negSquareWitness_one {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) :
    NegSquareWitness Γ (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).a
      (two * two) one :=
  (pureQuadratic_negSquareWitness (Γ := Γ) one).tensorLeft
    (pureQuadratic_valid (le_refl one))
    (pureQuadratic_valid hd)
    (RationalNegacyclic.integer_standard low)

/-- Lift `pureQuadratic_negSquareWitness d` via `NegSquareWitness.tensorRight` to
`imaginaryGenusTraceOrder d` (`j² + d · e = 0`). -/
theorem imaginaryGenus_negSquareWitness_d {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) :
    NegSquareWitness Γ (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).a
      (two * two) d :=
  (pureQuadratic_negSquareWitness (Γ := Γ) d).tensorRight
    (pureQuadratic_valid (le_refl one))
    (pureQuadratic_valid hd)
    (RationalNegacyclic.integer_standard low)

/-- At every degree-1 prime kernel of `(imaginaryGenusOrderProgram d).enlarged` over a
prime `m > d` (`prime d`, `d = 4c + 1`), both `m ≡ 1 (mod 4)` and `rb d m = 1` hold
unconditionally. -/
theorem imaginaryGenus_degreeOne_frob_split {M : PRAModel} {x : M.V}
    {c d m T : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hdm : lt d m ∈ theory M x)
    (k : PrimeKernel M x (imaginaryGenusOrderProgram d).enlarged.E (two * two) m T)
    (hdeg : (kernelDegree (imaginaryGenusOrderProgram d).enlarged.E (identityMat (two * two))
        (two * two) T m ≐ m) ∈ theory M x) :
    (rem m (two * two) ≐ one) ∈ theory M x ∧ (rb d m ≐ one) ∈ theory M x := by
  let p := imaginaryGenusOrderProgram d
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  have hgt2 : lt two m ∈ theory M x := ipra_fact [hd, hdm] => lt_of_le_of_lt hd.andE₁ hdm
  have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
  have hpow := rem_eq_one_of_primePowWitness p ord_p hm k hdeg hp2 hgt2
    (Supported.map (Supported.fact hd1) fun h => imaginaryGenus_primePowWitness h)
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x :=
    ipra_fact [hpow] => (congrAp2 remF (.eqRefl m) pw_two_two_se).eqSymm.eqTrans hpow
  have hw : Supported (theory M x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d) :=
    Supported.map (Supported.fact hd1) fun h => imaginaryGenus_negSquareWitness_d h
  have hneg := rb_neg_mul_one_of_negSquareWitness p ord_p hm k hdeg hw
  have hrb : (rb d m ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc, hm, hdm, hneg, hmod4]
    have hp := disc_parities_one disc
    have hsign := signBit_d_eq_par_half_of_neg_mul_one hd hp.andE₁ hp.andE₂ hm hdm hneg
    exact rb_of_sign_zero (hsign.eqTrans (mod4_parities hmod4).andE₂)
  exact ⟨hmod4, hrb⟩

end ImaginaryGenusFrobSplitting

-- ============================================================================
-- Section 2: Matched exponent-4 `natEulerTable` & geometric-shell bounds (`q = 4`)
-- ============================================================================

section MatchedExponentFourBounds

private theorem congrRb_se {n : ℕ} {Γ : List (Fm PTm n)} {p p' a a' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] rb p a ≐ rb p' a' := by
  unfold rb Foundations.BoundedReflection.exB Foundations.BoundedReflection.allB
  exact congrMonus (.eqRefl one) (congrAp2 (prodF _) hp (Common.congrPairT hp ha))

/-- Unconditional `natEulerTable` lower bound for `quadSplitPrimeSelector` at `q = 4`
with exact exponent `two * two = two * φ(4)` matching `quadSplitPrime_weight_mertens_upper`. -/
theorem imaginaryGenus_quadSplit_four_natEuler_lower {M : PRAModel} {x : M.V}
    {c d L N : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hL : le two L ∈ theory M x)
    (hN : (two + N ≐ pw two L) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    le (L * pw (denominator natEulerTable N (pairT d (two * two))) (two * two))
       (lowerCoefficient p.enlarged.e p.d p.enlarged.D d *
          pw (weight natEulerTable quadSplitPrimeSelector N (pairT d (two * two))) (two * two))
      ∈ theory M x := by
  intro p
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  have hdB : le d (succ d) ∈ theory M x := of_derivation .nil (le_succ_self d)
  have hmult : le p.d (two * two) ∈ theory M x := of_derivation .nil (le_refl (two * two))
  exact orderProgram_kernel_natEuler_lower p quadSplitPrimeSelector
    (L := L) (B := d) (N := N) (y := pairT d (two * two)) (mult := two * two)
    ord_p hL hN hmult (fun j₀ m T hm_eq hp hge pk hker => by
      have hm_prime : prime m ∈ theory M x :=
        ipra_fact [hm_eq, hp] => AnalyticNumberTheory.Valuation.prime_congr hm_eq.eqSymm hp
      have hm_ge : le (two + d) m ∈ theory M x :=
        ipra_fact [hm_eq, hge] => le_congr (.eqRefl _) hm_eq.eqSymm hge
      have hdm : lt d m ∈ theory M x := by
        ipra_derive [hm_ge]
        exact lt_of_lt_of_le (le_of_eq_add (d := one) (by ipra_ring)) hm_ge
      obtain ⟨hmod4, hrb_m⟩ := imaginaryGenus_degreeOne_frob_split hd disc hm_prime hdm pk hker
      have hrem_j1 : (rem (succ (succ j₀)) (two * two) ≐ rem one (two * two)) ∈ theory M x :=
        ipra_fact [hm_eq, hmod4] =>
          ((congrAp2 remF hm_eq.eqSymm (.eqRefl _)).eqTrans hmod4).eqTrans rem_one_four_se.eqSymm
      have hrb_j : (rb d (succ (succ j₀)) ≐ one) ∈ theory M x :=
        ipra_fact [hm_eq, hrb_m] => (congrRb_se (.eqRefl d) hm_eq.eqSymm).eqTrans hrb_m
      exact selected_quadSplitPrimeSelector_of_frob hp hd hdB hge hrem_j1 hrb_j)

/-- Unconditional geometric-shell quadratic-twist prime-layer lower bound at `q = 4`
for `prime d`, `d = 4c + 1`, instantiated from `ℤ[i]` (`B_H = 1`) and
`ℤ[i] ⊗ ℤ[√(-d)]` (`B_S = d`) via `quadTwist_geomShell_of_frobSplitting`. -/
theorem imaginaryGenus_quadSplit_four_geomShell_le_layers {D : PRAModel} {x : D.V}
    {X Y E₀ S c d : PTm 1}
    (hx : le one X ∈ theory D x)
    (hxy : le X Y ∈ theory D x)
    (hd : prime d ∈ theory D x)
    (disc : (d ≐ two * two * c + one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hSY :
      let p_H := traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one
      let p_S := imaginaryGenusOrderProgram d
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D d
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D one * pw two (Totient.phi (two * two))
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst (two * two)) (quadTwistMertensConst (two * two) d)
      le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x) :
    let p_H := traceToOrderProgram (TraceOrder.binary (zero : PTm 1)) one
    let p_S := imaginaryGenusOrderProgram d
    let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D d
    let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D one * pw two (Totient.phi (two * two))
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst (two * two)) (quadTwistMertensConst (two * two) d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d (two * two))))
      ∈ theory D x := by
  intro p_H p_S A₀ A₁
  have hq : le one (two * two) ∈ theory D x := of_derivation .nil pos_four_ig
  have hodd : (par d ≐ one) ∈ theory D x := ipra_fact [disc] => (disc_parities_one disc).andE₁
  have hcop : (gcd (two * two) d ≐ one) ∈ theory D x := ipra_fact [hodd] => coprime_four_of_odd hodd
  have hdB : le d (succ d) ∈ theory D x := of_derivation .nil (le_succ_self d)
  have ord_H : orderData p_H.E p_H.e p_H.d p_H.D ∈ theory D x :=
    of_derivation .nil binaryZero_orderData
  have ord_S : orderData p_S.E p_S.e p_S.d p_S.D ∈ theory D x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  have hpH_d : ([] : List (Fm PTm 1)) ⊢[PRAAx] p_H.d ≐ two :=
    (pw_succ two zero).eqTrans ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))
  have hdeg_H : le p_H.d (Totient.phi (two * two)) ∈ theory D x :=
    of_derivation .nil (le_congr hpH_d.eqSymm phi_four_eq_two_se.eqSymm (le_refl two))
  have hdeg_S : le p_S.d (two * Totient.phi (two * two)) ∈ theory D x :=
    of_derivation .nil (le_congr (.eqRefl (two * two))
      (congrMul (.eqRefl two) phi_four_eq_two_se).eqSymm (le_refl (two * two)))
  exact quadTwist_geomShell_of_frobSplitting p_H p_S (B_H := one) (B_S := d)
    hx hxy hq hd hodd hcop hdB hE₀ ord_H ord_S hdeg_H hdeg_S hSY
    (fun m T hm hge pk hker => by
      have hgt2 : lt two m ∈ theory D x := by
        ipra_derive [hge]
        exact lt_of_lt_of_le (le_of_eq_add (d := zero) (by ipra_ring)) hge
      have hp2 : prime two ∈ theory D x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
      have hpow := rem_eq_one_of_primePowWitness p_H ord_H hm pk hker hp2 hgt2
        (Supported.pure fun _ => PrimePowWitness.binary zero)
      exact ipra_fact [hpow] =>
        ((congrAp2 remF (.eqRefl m) pw_two_two_se).eqSymm.eqTrans hpow).eqTrans rem_one_four_se.eqSymm)
    (fun m T hm hge pk hker => by
      have hdm : lt d m ∈ theory D x := by
        ipra_derive [hge]
        exact lt_of_lt_of_le (le_of_eq_add (d := one) (by ipra_ring)) hge
      obtain ⟨hmod4, hrb⟩ := imaginaryGenus_degreeOne_frob_split hd disc hm hdm pk hker
      exact ⟨ipra_fact [hmod4] => hmod4.eqTrans rem_one_four_se.eqSymm, hrb⟩)

end MatchedExponentFourBounds

-- ============================================================================
-- Section 3: Unconditional `TagLaws` & exponent-2 `euler_tags` on `ℤ[√(-d)]`
-- ============================================================================

section UnconditionalExponentTwoUpper

private theorem enlarged_d_eq_se (r : OrderProgram) : r.enlarged.d = r.d := rfl

private theorem pureQuadratic_enlarged_d_eq_two_se (d : PTm 1) :
    (pureQuadraticOrderProgram d).enlarged.d = two :=
  (enlarged_d_eq_se (pureQuadraticOrderProgram d)).trans rfl

private theorem pureQuadratic_enlarged_multiple_two_se {M : PRAModel} {x : M.V} {d m : PTm 1}
    (ord_q : orderData (pureQuadraticOrderProgram d).E (pureQuadraticOrderProgram d).e
      (pureQuadraticOrderProgram d).d (pureQuadraticOrderProgram d).D ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D
      (m * classDenominator two q.enlarged.D) :=
  (congrArg
    (fun d₀ => ClassPresentations M x (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      (m * classDenominator d₀ (pureQuadraticOrderProgram d).enlarged.D))
    (pureQuadratic_enlarged_d_eq_two_se d)).mp
    (OrderProgram.enlarged_multiple (p := pureQuadraticOrderProgram d) ord_q hm)

private theorem opaque_tagImage_laws {M : PRAModel} {x : M.V} {u : OrderProgram} {k : PTm 1}
    {F G : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (pres_u : ClassPresentations M x u.E u.e u.d u.D k)
    (cong : (u.tagImage F G).ProductCongruence M x k) :
    (u.tagImage F G).TagLaws M x
      ((u.tagImage F G).productTag k F)
      ((u.tagImage F G).productTag k G) :=
  cong.laws ord_u pres_u

private theorem opaque_euler_tags_at_card {M : PRAModel} {x : M.V} {u : OrderProgram}
    {k L r : PTm 1} {F G W : PTm 2}
    (ord_u : orderData u.E u.e u.d u.D ∈ theory M x)
    (hL : le one L ∈ theory M x)
    (pres_u : ClassPresentations M x u.enlarged.E u.enlarged.e u.enlarged.d u.enlarged.D k)
    (cong : (u.enlarged.tagImage F G).ProductCongruence M x k)
    (hcard : ((u.enlarged.tagImage F G).card ≐ r) ∈ theory M x)
    (hsel :
      let qE := u.enlarged
      let c_img := qE.tagImage F G
      let H := pw two L
      let b := upperTable qE.E qE.e qE.d qE.D c_img.card L
      ∀ t, lt t (b.orderedCount H two) ∈ theory M x →
        lt t (b.orderedCount H one) ∈ theory M x →
        Foundations.WeightedSelection.selected M x W t (var 0) →
        ((b.tagImage F G).label ((b.orderedRows H).withPartners.step t b.principal) ≐ zero)
          ∈ theory M x) :
    let qE := u.enlarged
    let c_img := qE.tagImage F G
    let H := pw two L
    let b := upperTable qE.E qE.e qE.d qE.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    le (pw (weight g W N (var 0)) r)
       (upperCoefficient qE.e qE.d qE.D c_img.card * L *
          pw (denominator g N (var 0)) r) ∈ theory M x := by
  intro qE c_img H b g N
  have hmax := OrderProgram.enlarged_maximal (p := u) ord_u
  have law := opaque_tagImage_laws hmax.data pres_u cong
  have hideal : fullIdeal b.E b.A b.d ∈ theory M x :=
    ipra_fact [o := hmax.data] => order_ideal o
  have hcap := (euler_capacity (M := M) (x := x) qE.E qE.e qE.d qE.D
    (identityMat qE.d) c_img.card L (classSurfaceCost qE.e qE.d qE.D)).1
  have hmb := maximal_of_all (b := b) hmax.test
  have factors := ordered_product_tags (b := b) (B := H) (F := F) (G := G) (W := W)
    hmax.data hideal hcap hmb pres_u cong hsel
  have hraw := OrderProgram.euler_tags (p := u) (L := L) (F := F) (G := G) (W := W)
    ord_u hL law factors
  ipra_derive [hraw, hcard]
  exact le_congr
    (congrAp2 powF hcard (.eqRefl _))
    (congrMul (.eqRefl _) (congrAp2 powF hcard (.eqRefl _)))
    hraw

/-- Unconditional `TagLaws` for the joint `modFourTag × orbitReader` image on
`(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`). -/
theorem imaginaryGenus_residueOrbit_tagLaws {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let c_img := q.enlarged.tagImage F G
    c_img.TagLaws M x (c_img.productTag k_q F) (c_img.productTag k_q G) := by
  intro p q k_p k_q ν U F G c_img
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have pres_q := pureQuadratic_enlarged_multiple_two_se ord_q
    (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have cong : c_img.ProductCongruence M x k_q :=
    imaginaryGenus_residueOrbit_productCongruence hd disc
  exact opaque_tagImage_laws ord_qe pres_q cong

/-- **Class-number-independent exponent-2 Euler upper bound** on
`(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`): combines
`OrderProgram.euler_tags`, `ordered_product_tags`, and `imaginaryGenus_residueOrbit_card_eq`
(`(q.enlarged.tagImage F G).card ≐ two`). -/
theorem imaginaryGenus_euler_tags_two {M : PRAModel} {x : M.V} {c d L : PTm 1} {W : PTm 2}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hL : le one L ∈ theory M x)
    (hsel :
      let p := imaginaryGenusOrderProgram d
      let q := pureQuadraticOrderProgram d
      let k_p := classDenominator p.d p.enlarged.D
      let k_q := (two * two) * classDenominator two q.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
      let U := normReader p.enlarged q.enlarged ν two k_p
      let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
      let G := orbitReader p.enlarged q.enlarged U k_q
      let c_img := q.enlarged.tagImage F G
      let H := pw two L
      let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D c_img.card L
      ∀ t, lt t (b.orderedCount H two) ∈ theory M x →
        lt t (b.orderedCount H one) ∈ theory M x →
        Foundations.WeightedSelection.selected M x W t (var 0) →
        ((b.tagImage F G).label ((b.orderedRows H).withPartners.step t b.principal) ≐ zero)
          ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let c_img := q.enlarged.tagImage F G
    let H := pw two L
    let b := upperTable q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D c_img.card L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    le (pw (weight g W N (var 0)) two)
       (upperCoefficient q.enlarged.e q.enlarged.d q.enlarged.D c_img.card * L *
          pw (denominator g N (var 0)) two) ∈ theory M x := by
  intro p q k_p k_q ν U F G c_img H b g N
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_q := pureQuadratic_enlarged_multiple_two_se ord_q
    (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have cong : c_img.ProductCongruence M x k_q :=
    imaginaryGenus_residueOrbit_productCongruence hd disc
  have hcard := imaginaryGenus_residueOrbit_card_eq hd disc
  exact opaque_euler_tags_at_card ord_q hL pres_q cong hcard hsel

end UnconditionalExponentTwoUpper

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
