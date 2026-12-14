import IPRADerivations.Algebra.DividedPowers.MixedRatio

/-! # Extracting the mixed power at (δ, 1)

When α² = −δ, the two speeds α ± δ come from (δ, 1) and
(1 + α)α. The first ratio contains the δ-th power of the ratio
at 1 + α by definition. Composition of speeds gives the same
power in the second ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
    (c : TableContext Γ)

theorem theta_ratio_comp (T u v i j : PTm n) (ht : Principal c T) :
    let H z k := ofJet c (thetaRatio c.q c.F c.R c.S c.N T z k)
    H (coeffMul c.q c.F c.R c.S u v) (i * j) =
      jetPow c (H u i) j * jetRescaleHom c u (H v j) := by
  refine weight_ratio_of_mul (i * j) ht ?_
  rw [of_jet_congr c (jet_rescale_comp _ _ _ _ _ u v T c.hq c.hF c.hR)]
  change jetRescaleHom c u (jetRescaleHom c v (ofJet c T)) = _
  rw [← theta_ratio_mul v j ht, map_mul, rescale_jetPow, ← theta_ratio_mul u i ht,
    jetPow_mul, jetPow_pow]
  ring

theorem mixed_ratio_special (X T α δ : PTm n)
    (pair : ThetaPair c X T α (coeffScalar c.q c.F c.R c.S δ))
    (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N)
    (hα : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ)) :
    let H l m := ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ l m)
    let U l m := ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l m)
    let D z := jetRescaleHom c z (ofJet c X)
    let L := mixedSpeed c.q c.F c.R c.S one one α
    jetPow c (H one one) (two * δ) * (U δ one * jetRescaleHom c L (H zero one)) =
      H zero one ^ 2 * H δ zero ^ 2 * (1 - D α * D (coeffScalar c.q c.F c.R c.S δ)) := by
  intro H U D L
  let M l m := mixedSpeed c.q c.F c.R c.S l m α
  let N := mixedNorm δ
  have hz := mixed_speed_zero_one _ _ _ _ _ c.hq c.hF c.hR hα
  have plus := mixed_speed_alpha_add_delta _ _ _ _ δ _ c.hq c.hF c.hR hα
  have minus := (mixed_speed_one_one_mul_alpha _ _ _ _ δ _ c.hq c.hF c.hR hα sq).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) hz.eqSymm)
  have hd := mixed_speed_delta_zero c.q c.F c.R c.S δ α (table_modulus_pos c)
  let f z := ofJet c (jetRescale c.q c.F c.R c.S c.N z T)
  have eq {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) : f x = f y :=
    of_jet_congr c (jet_rescale_congr _ _ _ _ _ e (.eqRefl _))
  unfold ThetaPair at pair
  dsimp only at pair
  dsimp only [f] at eq
  rw [eq plus, eq minus, eq hz.eqSymm, eq hd.eqSymm] at pair
  have norm : Γ ⊢[PRAAx] N δ one + N one one * N zero one ≐
      N zero one + N zero one + N δ zero + N δ zero := by
    dsimp only [N, mixedNorm]
    ipra_ring
  let inv := ofJet c (jetPower c.q c.F c.R c.S c.N T (pred (pw c.q c.N)))
  refine Eq.trans ?_ (jet_pair_correct c pair inv _ _ _ _ norm)
  change _ = H δ one * ofJet c (thetaRatio c.q c.F c.R c.S c.N T
    (coeffMul c.q c.F c.R c.S L (M zero one)) (N one one * N zero one))
  have hu : U δ one * jetPow c (H one one) (mixedTerm δ one) = H δ one :=
    mixed_ratio_mul α δ δ one ht hn
  have h0 : Γ ⊢[PRAAx] N zero one ≐ δ := by
    dsimp only [N, mixedNorm]
    ipra_ring
  have hc : ofJet c (thetaRatio c.q c.F c.R c.S c.N T
      (coeffMul c.q c.F c.R c.S L (M zero one)) (N one one * N zero one)) =
      jetPow c (H one one) (N zero one) * jetRescaleHom c L (H zero one) :=
    theta_ratio_comp c T L (M zero one) (N one one) (N zero one) ht
  rw [← hu, hc, jetPow_congr c _ (mixed_term_special δ), jetPow_congr c _ h0,
    ← jet_pair_special]
  ring

#print axioms theta_ratio_comp
#print axioms mixed_ratio_special

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
