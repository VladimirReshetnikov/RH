import IPRADerivations.Algebra.FiniteSeries.TowerResidueSquare
import IPRADerivations.Algebra.FiniteSeries.GramResolution
import IPRADerivations.Algebra.FiniteSeries.MapFourier
import IPRADerivations.Algebra.FiniteSeries.FourierRoutes
import IPRADerivations.Algebra.FiniteSeries.ColumnPartners
import IPRADerivations.Algebra.FiniteSeries.MapSeparation
import IPRADerivations.Algebra.FiniteSeries.GapExchange
import IPRADerivations.Algebra.FiniteSeries.PairingColumns
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.WeightedSupport

/-! # Fourier Contraction and Lifted Weighted Source Sums in Arbitrary Ramified Towers

Connects `ResidueInclusion`, `TowerResidueSquare`, `FourierFrame`, `FourierRoutes`,
`ColumnPartners`, `MapSeparation`, `GramResolution`, `PairingColumns`, `GapExchange`,
`WeightedSum`, `WeightedSupport`, and `TowerSourceLift` outside `GRH/` (zero `GRH` imports):

- **Section 1 (`weightedSum` Transport)**:
  proves `jet_map_scale_monic` and `jet_map_weighted_sum` (complementing
  `WeightedSupport`'s `weighted_sum_support`, `weighted_sum_vanish`, and
  `weighted_sum_normalized`).
- **Section 2 (Routed Pair Sums & Coupled Edge-Power Resolution)**: defines
  `routedPairSum`, `coupledRow`, and `coupledTarget`, and proves
  `jet_mul_act_unit`, `gram_route_pair_resolution`, and
  `gap_family_coupled_resolution` for arbitrary (possibly nilpotent) common
  edge coefficients `Λ`.
- **Section 3 (Fourier Contraction in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`)**: lifts
  `separatedPowers` from the residue field `k = (ℤ/p)[ȳ]/(f₀(ȳ))` to `𝒜̄` via
  `residue_inclusion`, derives the dual Fourier frame and column-partner Gram rows
  (`tower_residue_fourier_data`, `tower_residue_fourier_gram`,
  `tower_residue_fourier_gram_copies`), and contracts `gapFamily` into
  `coupledTarget` inside `𝒜̄` (`tower_residue_fourier_resolution`).
- **Section 4 (Lifted Weighted Source Sums in `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − p U₀)`
  & `E → 𝒜' → 𝒜̄ ← k` Compatibility)**: proves `tower_weighted_source_lift`,
  `tower_weighted_source_lift_scalar`, `jet_map_gap_series`, and
  `tower_residue_coeff_from_E` bridging Hensel-embedded `E`-coefficients with
  `residue_inclusion` images in `𝒜̄`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (dvd_trans_all)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.OppositeResidues (oppositeTable subst_oppositeTable)
open LeanProofs.IPRA.Foundations.PermutationTables (routes subst_routes route_at subst_siteMap site_map_at site_map_range)
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open MonicCoefficients (monic_unit_action)

private theorem subst_up_shift_7d {k m : ℕ} (σ : Fin k → PTm m) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  simp only [Syn.shift, Syn.subst_subst]
  congr 1

private theorem subst_up_subst_shift_7d {k m : ℕ} (σ : Fin k → PTm m) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) t) = Syn.shift (Syn.subst σ t) :=
  subst_up_shift_7d σ t

section WeightedSumTransport

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism commutes with `jetScale` at any natural scalar `c`. -/
theorem jet_map_scale_monic [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (q F R S p J r s x N c A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le two p) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S p J r s x) :
    Γ ⊢[PRAAx] jetMap φ N x (jetScale q F N c A) ≐ jetScale p J N c (jetMap φ N x A) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  refine sequence_congr_bounded (jetMapBody φ) jetScaleBody _ _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, hp, hJ, hr, hom]
    using [subst_coeffHom, subst_jetScale, subst_jetScaleData, subst_jetMap, pw]
  refine (jet_map_body φ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (congrInst2 φ (jet_scale_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale_of_hom φ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hp hJ hr hom).eqTrans
    (scalar_right_congr _ _ _ (jet_map_at φ _ _ _ _ hi).eqSymm)

/-- Transport a `weightedSum` termwise along a coefficient homomorphism. -/
theorem jet_map_weighted_sum [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ f g : PTm 2) (q F R S p J r s x N m W y z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le two p) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S p J r s x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap φ (Syn.shift N) (Syn.shift x) (inst2 f (var 0) (Syn.shift y)) ≐
        inst2 g (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap φ N x (weightedSum f q F N m W y) ≐ weightedSum g p J N m W z := by
  unfold weightedSum
  refine jet_map_sum φ (weightedBody f) (weightedBody g) q F R S p J r s x N m _ _ hom ?_
  ipra_enter [hi] with [hq, hF, hR, hp, hJ, hr, hom]
    using [subst_weightedData, subst_jetMap, subst_coeffHom, subst_inst2, pw]
  refine (jet_map_congr φ _ _ (weighted_at f _ _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (weighted_at g _ _ _ _ _ _).eqSymm)
  refine (jet_map_scale_monic φ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hp hJ hr hom).eqTrans ?_
  exact jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hi)

end WeightedSumTransport

section CoupledResolution

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying any jet on the right by the unit action of `coeffUnit` cancels the action,
without requiring reduced entries on `A` or `B`. -/
theorem jet_mul_act_unit [MonicCoefficients] [CoordinateCoefficients] (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAct q F R S N (coeffUnit q F R S) B) ≐ jetMul q F R S N A B := by
  have pos := le_trans Common.one_le_two hq
  refine sequence_congr_bounded (productBody jetEntry jetEntry) (productBody jetEntry jetEntry) _ _ _ ?_
  ipra_enter [hm] with [hq, hF, hR, pos] using [subst_productData, subst_jetAct, subst_coeffUnit, pw]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _ _ _ _).eqSymm)
  unfold cauchy
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq, hF, hR, pos, hm] using [subst_crossData, subst_jetAct, subst_coeffUnit, pw]
  have hmi := lt_of_le_of_lt (Common.monus_le_self (var 1) (var 0)) hm
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ((jet_entry _ _).eqTrans (jet_act_at _ _ _ _ _ _ _ _ hmi))).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_unit_action _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ one _ _ pos hF).eqTrans ?_
  refine (one_product _ _ _ _ _ _ pos).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _).eqSymm

def routedPairData (p F R S N Z e T_map : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT N Z) (pairT e T_map))
omit [Coefficients] in
ipra_subst routedPairData

def routedPairBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  let p := fstT a
  let F := sndT a
  let R := fstT b
  let S := sndT b
  let N := fstT c
  let Z := sndT c
  let e := fstT d
  let T_map := sndT d
  jetMul p F R S N (jetPower p F R S N (entry Z (var 0)) (pw p e)) (entry Z (entry T_map (var 0)))

theorem routed_pair_at (p F R S N Z e T_map u : PTm n) :
    Γ ⊢[PRAAx] inst2 routedPairBody u (routedPairData p F R S N Z e T_map) ≐
      jetMul p F R S N (jetPower p F R S N (entry Z u) (pw p e)) (entry Z (entry T_map u)) := by
  ipra_eval [routedPairBody, routedPairData, subst_jetMul, subst_jetPower, subst_entry, pw]

/-- The routed quadratic pair sum `∑_{u < t} Z_u^(p^e) · Z_{T(u)}`. -/
def routedPairSum (p F R S N t Z e T_map : PTm n) :=
  jetSum routedPairBody p F N t (routedPairData p F R S N Z e T_map)
omit [Coefficients] in
ipra_subst routedPairSum [subst_jetSum, subst_routedPairData]

def coupledEdgeData (p F R S N t Z E R_maps Λ : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT N t) (pairT (pairT Z E) (pairT R_maps Λ)))
omit [Coefficients] in
ipra_subst coupledEdgeData

def coupledEdgeBody : PTm 2 :=
  let j := fstT (var 1)
  let x := sndT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let d := sndT (sndT x)
  let p := fstT a
  let F := sndT a
  let R := fstT b
  let S := sndT b
  let N := fstT c
  let t := sndT c
  let Z := fstT (fstT d)
  let E := sndT (fstT d)
  let R_maps := fstT (sndT d)
  let Λ := sndT (sndT d)
  let i := var 0
  jetAct p F R S N (coeffScale p F one (entry (entry Λ i) j))
    (jetPower p F R S N (routedPairSum p F R S N t Z (entry E i) (entry R_maps i)) (pw p j))

theorem coupled_edge_at (p F R S N t Z E R_maps Λ j i : PTm n) :
    Γ ⊢[PRAAx] inst2 coupledEdgeBody i (pairT j (coupledEdgeData p F R S N t Z E R_maps Λ)) ≐
      jetAct p F R S N (coeffScale p F one (entry (entry Λ i) j))
        (jetPower p F R S N (routedPairSum p F R S N t Z (entry E i) (entry R_maps i)) (pw p j)) := by
  ipra_eval [coupledEdgeBody, coupledEdgeData, subst_jetAct, subst_coeffScale, subst_jetPower,
    subst_routedPairSum, subst_entry, pw]

/-- Sum over edge indices `i < r` at Frobenius degree `j`. -/
def coupledRow (p F R S N t Z E R_maps Λ r j : PTm n) :=
  jetSum coupledEdgeBody p F N r (pairT j (coupledEdgeData p F R S N t Z E R_maps Λ))
omit [Coefficients] in
ipra_subst coupledRow [subst_jetSum, subst_coupledEdgeData]

def coupledTargetBody : PTm 2 :=
  let r := fstT (var 1)
  let x := sndT (var 1)
  let a := fstT (fstT x)
  let N := fstT (fstT (sndT x))
  jetSum coupledEdgeBody (fstT a) (sndT a) N r (pairT (var 0) x)

theorem coupled_target_at (p F R S N t Z E R_maps Λ r j : PTm n) :
    Γ ⊢[PRAAx] inst2 coupledTargetBody j (pairT r (coupledEdgeData p F R S N t Z E R_maps Λ)) ≐
      coupledRow p F R S N t Z E R_maps Λ r j := by
  unfold coupledRow
  ipra_eval [coupledTargetBody, coupledEdgeData, subst_jetSum]

/-- Full coupled edge-power target `∑_{j < d} ∑_{i < r} Λ_{ij} · (∑_{u < t} Z_u^(p^{E_i}) Z_{R_i(u)})^(p^j)`
in any monic packet `(p, F, R, S)`. -/
def coupledTarget (p F R S N t Z E R_maps Λ r d : PTm n) :=
  jetSum coupledTargetBody p F N d (pairT r (coupledEdgeData p F R S N t Z E R_maps Λ))
omit [Coefficients] in
ipra_subst coupledTarget [subst_jetSum, subst_coupledEdgeData]

/-- Resolve a single `formPairing` into a `routedPairSum` given `gramRow` along `T_map`. -/
theorem gram_route_pair_resolution [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F R S N t M Z W e m T_map : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (route : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (entry (Syn.shift T_map) (var 0)) (Syn.shift t)))
    (grams : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      gramRow (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift t)
        (Syn.shift M) (Syn.shift W) (Syn.shift e) (Syn.shift m) (var 0) (entry (Syn.shift T_map) (var 0)))) :
    Γ ⊢[PRAAx] formPairing p F R S N t M Z W e m ≐ routedPairSum p F R S N t Z e T_map := by
  unfold routedPairSum
  refine pairing_columns routedPairBody p F R S N t M Z W e m (routedPairData p F R S N Z e T_map)
    hp hF hR ?_
  ipra_enter [hu] with [hp, hF, hR]
    using [subst_prime, subst_routedPairData, subst_jetMul, subst_jetPower, subst_entry, subst_resolvedForm, pw]
  have h2p := hp.andE₁
  have hj := route.allOpen.wk.impE hu
  have row := grams.allOpen.wk.impE hu
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (gram_resolution _ _ _ _ _ _ _ _ _ _ _ _ _ h2p hF hR hj row)).eqTrans ?_
  exact (jet_mul_act_unit _ _ _ _ _ _ _ h2p hF hR).eqTrans (routed_pair_at _ _ _ _ _ _ _ _ _).eqSymm

omit [Coefficients] in
private theorem route_row_at (R_maps r t i : PTm n)
    (routes_ok : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        lt (entry (entry (Syn.shift (Syn.shift R_maps)) (var 1)) (var 0)) (Syn.shift (Syn.shift t)))))
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      lt (entry (Syn.shift (entry R_maps i)) (var 0)) (Syn.shift t)) := by
  have h1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.subst (fun k => var k.succ) t) ⟶
      lt (entry (entry (Syn.subst (fun k => var k.succ) R_maps) (Syn.shift i)) (var 0))
        (Syn.subst (fun k => var k.succ) t)) := by
    ipra_elim routes_ok at i with [hi] using [subst_entry, Syn.subst_shift, Syn.shift_subst]
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      lt (entry (entry (Syn.shift R_maps) (Syn.shift i)) (var 0)) (Syn.shift t)) at h1
  have heq : Syn.shift (entry R_maps i) = entry (Syn.shift R_maps) (Syn.shift i) := subst_entry _ _ _
  rw [heq]
  exact h1

private theorem gram_row_family_at (p F R S t M W E m R_maps r i : PTm n)
    (grams_ok : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        gramRow (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift R))
          (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift M))
          (Syn.shift (Syn.shift W)) (entry (Syn.shift (Syn.shift E)) (var 1))
          (Syn.shift (Syn.shift m)) (var 0)
          (entry (entry (Syn.shift (Syn.shift R_maps)) (var 1)) (var 0)))))
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      gramRow (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift t)
        (Syn.shift M) (Syn.shift W) (Syn.shift (entry E i)) (Syn.shift m) (var 0)
        (entry (Syn.shift (entry R_maps i)) (var 0))) := by
  have h1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.subst (fun k => var k.succ) t) ⟶
      gramRow (Syn.subst (fun k => var k.succ) p) (Syn.subst (fun k => var k.succ) F)
        (Syn.subst (fun k => var k.succ) R) (Syn.subst (fun k => var k.succ) S)
        (Syn.subst (fun k => var k.succ) t) (Syn.subst (fun k => var k.succ) M)
        (Syn.subst (fun k => var k.succ) W)
        (entry (Syn.subst (fun k => var k.succ) E) (Syn.shift i))
        (Syn.subst (fun k => var k.succ) m) (var 0)
        (entry (entry (Syn.subst (fun k => var k.succ) R_maps) (Syn.shift i)) (var 0))) := by
    ipra_elim grams_ok at i with [hi] using [subst_gramRow, subst_entry, Syn.subst_shift, Syn.shift_subst]
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      gramRow (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift t)
        (Syn.shift M) (Syn.shift W) (entry (Syn.shift E) (Syn.shift i)) (Syn.shift m) (var 0)
        (entry (entry (Syn.shift R_maps) (Syn.shift i)) (var 0))) at h1
  have heqE : Syn.shift (entry E i) = entry (Syn.shift E) (Syn.shift i) := subst_entry _ _ _
  have heqR : Syn.shift (entry R_maps i) = entry (Syn.shift R_maps) (Syn.shift i) := subst_entry _ _ _
  rw [heqE, heqR]
  exact h1

/-- Resolve the full `gapFamily` over a packet `(p, F, R, S)` into `coupledTarget` for
arbitrary (possibly nilpotent) common edge coefficients `Λ`. -/
theorem gap_family_coupled_resolution [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F R S N t M Z E R_maps Λ r d W m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (routes_ok : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        lt (entry (entry (Syn.shift (Syn.shift R_maps)) (var 1)) (var 0)) (Syn.shift (Syn.shift t)))))
    (grams_ok : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        gramRow (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift R))
          (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift t)) (Syn.shift (Syn.shift M))
          (Syn.shift (Syn.shift W)) (entry (Syn.shift (Syn.shift E)) (var 1))
          (Syn.shift (Syn.shift m)) (var 0)
          (entry (entry (Syn.shift (Syn.shift R_maps)) (var 1)) (var 0))))) :
    Γ ⊢[PRAAx] gapFamily p F R S N t M Z E Λ r d W m ≐
      coupledTarget p F R S N t Z E R_maps Λ r d := by
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  unfold coupledTarget
  refine gap_family_exchange coupledTargetBody p F R S N t M Z E Λ r d W m
    (pairT r (coupledEdgeData p F R S N t Z E R_maps Λ)) posp ?_
  ipra_enter [hj] with [hp, hF, hR, routes_ok, grams_ok] using [subst_prime, subst_coupledEdgeData,
    subst_weightedSum, subst_familyData, subst_gramRow, subst_entry, Syn.subst_shift, Syn.shift_subst, pw]
  refine Prf.eqTrans ?_ (coupled_target_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  unfold coupledRow
  refine gap_row_exchange coupledEdgeBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR ?_
  ipra_enter [hi] with [hp, hF, hR, routes_ok, grams_ok] using [subst_prime, subst_coupledEdgeData,
    subst_pairedGap, subst_coeffScale, subst_gramRow, subst_entry, Syn.subst_shift, Syn.shift_subst, pw]
  refine Prf.eqTrans ?_ (coupled_edge_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  unfold pairedGap
  simp only [subst_up_shift_7d, subst_up_subst_shift_7d] at routes_ok grams_ok
  have r_i := route_row_at _ _ _ _ routes_ok hi
  have g_i := gram_row_family_at _ _ _ _ _ _ _ _ _ _ _ _ grams_ok hi
  exact jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ (gram_route_pair_resolution _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR r_i g_i) (.eqRefl _))

end CoupledResolution

section TowerFourier

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem le_succ_of_mul_bound {I a G N : PTm n}
    (hI : Γ ⊢[PRAAx] le one I) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (sizeG : Γ ⊢[PRAAx] lt (succ G) N) :
    (Γ ⊢[PRAAx] lt a N) ∧ (Γ ⊢[PRAAx] le (succ a) N) := by
  have haG : Γ ⊢[PRAAx] le a G := le_congr (one_mul a) hGI (Common.mul_le_mul hI (le_refl a))
  have haN1 : Γ ⊢[PRAAx] le (succ a) N := le_of_lt (lt_of_le_of_lt (Common.succ_le_succ haG) sizeG)
  exact ⟨lt_of_le_of_lt haG (lt_of_le_of_lt (le_succ_self G) sizeG), haN1⟩

omit [PackedMonicCoefficients] in
/-- Transport the Fourier data (`dualFrame` and `columnPartnerFamily`) from `k = (ℤ/p)[ȳ]/(f₀)`
to the truncated tower `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` via `residue_inclusion` at `y^(p^m)` (`p^m ≥ I`). -/
theorem tower_residue_fourier_data (p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T Q H Z_I K scale
    let Y := fourierTable p G rI T Q H Z_I (oppositeTable H Q K) scale
    Γ ⊢[PRAAx] dualFrame p G rI T Q M Y (constantWeights H w_mult) H ⋏
      columnPartnerFamily p G rI T Q M Y H E_gaps T_maps r := by
  intro rI w_I Z_I M Y
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hG1 := le_trans Common.one_le_two hG
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have ⟨haN, haN1⟩ := le_succ_of_mul_bound hI hGI sizeG
  have leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one :=
    (congrAp2 remF hA1 (.eqRefl p)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posp) h2p).andE₂
  have hAp := scalar_image_vanish p p G N A a posp posp selfp highp
  have topp := scalar_image_top p p G rI T N A a h2p posp selfp hG1 hrI haN leadp
  have hom_inc := residue_inclusion p G N A I a T S₀ m hp hG hGI sizeG ha haN1 hAp topp hA1 hm
  have sep_body := map_separated_powers packedEvalBody p a _ S₀ p G rI T
    (packedEvalData p G rI T w_I a) Z_k H hom_inc rootk
  have hZ : Γ ⊢[PRAAx] inst2 packedEvalBody Z_k (packedEvalData p G rI T w_I a) ≐ Z_I :=
    monic_eval_at p G rI T w_I a Z_k
  have sep_I : Γ ⊢[PRAAx] separatedPowers p G rI T Z_I H := by
    ipra_rw [hZ] at sep_body using [subst_separatedPowers]
    exact sep_body
  have frame := fourier_frame p G rI T Z_I H Q K scale w_mult hp hG1 hrI hH sep_I inj norm
  have cols := fourier_site_partners p G rI T Z_I H Q K E_gaps T_maps B_maps r scale
    hp hG1 hrI hH sep_I perm labels
  exact .andI frame cols

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem column_partner_family_at (p I R S Q M Y H E T r i : PTm n)
    (cp : Γ ⊢[PRAAx] columnPartnerFamily p I R S Q M Y H E T r)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] columnPartners p I R S Q M Y (entry E i) H (entry T i) := by
  unfold columnPartnerFamily at cp
  ipra_elim cp at i with [hi] using [subst_columnPartners, subst_entry, Syn.subst_shift, Syn.shift_subst]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem gram_family_of_dual_and_partners (p F R S Q M Y W H E T B r : PTm n)
    (perm : Γ ⊢[PRAAx] routes T B Q r)
    (df : Γ ⊢[PRAAx] dualFrame p F R S Q M Y W H)
    (cp : Γ ⊢[PRAAx] columnPartnerFamily p F R S Q M Y H E T r) :
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
        lt (entry (entry (Syn.shift (Syn.shift T)) (var 1)) (var 0)) (Syn.shift (Syn.shift Q))))) ∧
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
        gramRow (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift R))
          (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift Q)) (Syn.shift (Syn.shift M))
          (Syn.shift (Syn.shift W)) (entry (Syn.shift (Syn.shift E)) (var 1))
          (Syn.shift (Syn.shift H)) (var 0)
          (entry (entry (Syn.shift (Syn.shift T)) (var 1)) (var 0))))) := by
  constructor
  · ipra_enter [hi] with [perm] using [subst_routes, subst_entry, Syn.subst_shift, Syn.shift_subst]
    have sm := (route_at _ _ _ _ _ perm hi).andE₁
    ipra_enter [hu] with [sm] using [subst_siteMap, subst_entry, Syn.subst_shift, Syn.shift_subst]
    exact (site_map_at _ _ _ _ sm hu).andE₁
  · ipra_enter [hi] with [perm, df, cp]
      using [subst_routes, subst_dualFrame, subst_columnPartnerFamily, subst_gramRow, subst_entry,
        Syn.subst_shift, Syn.shift_subst]
    have sm := (route_at _ _ _ _ _ perm hi).andE₁
    have col_i := column_partner_family_at _ _ _ _ _ _ _ _ _ _ _ _ cp hi
    ipra_enter [hu] with [df, col_i, sm]
      using [subst_dualFrame, subst_columnPartners, subst_siteMap, subst_gramRow, subst_entry,
        Syn.subst_shift, Syn.shift_subst]
    have hj := (site_map_at _ _ _ _ sm hu).andE₁
    exact gram_row_of_dual _ _ _ _ _ _ _ _ _ _ _ _ df
      (column_partner_at _ _ _ _ _ _ _ _ _ _ _ col_i hu) hj

omit [PackedMonicCoefficients] in
/-- Pointwise Gram-row resolution in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` at edge `i < r`, column `u < Q`. -/
theorem tower_residue_fourier_gram (p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r)
    (hi : Γ ⊢[PRAAx] lt i r) (hu : Γ ⊢[PRAAx] lt u Q) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T Q H Z_I K scale
    Γ ⊢[PRAAx] gramRow p G rI T Q M (constantWeights H w_mult) (entry E_gaps i) H u (entry (entry T_maps i) u) := by
  intro rI w_I Z_I M
  let Y := fourierTable p G rI T Q H Z_I (oppositeTable H Q K) scale
  have data := tower_residue_fourier_data p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk inj norm perm labels
  have sp := route_at T_maps B_maps Q r i perm hi
  have hj := (site_map_at _ _ _ _ sp.andE₁ hu).andE₁
  have col_i : Γ ⊢[PRAAx] columnPartners p G rI T Q M Y (entry E_gaps i) H (entry T_maps i) := by
    have cp := data.andE₂
    unfold columnPartnerFamily at cp
    ipra_elim cp at i with [hi] using [subst_columnPartners, subst_entry]
  exact gram_row_of_dual _ _ _ _ _ _ _ _ _ _ _ _ data.andE₁
    (column_partner_at _ _ _ _ _ _ _ _ _ _ _ col_i hu) hj

omit [PackedMonicCoefficients] in
/-- Copied-coordinate Fourier Gram-row resolution on `Q * copies` in `𝒜̄`. -/
theorem tower_residue_fourier_gram_copies
    (p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k copies i u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r)
    (hi : Γ ⊢[PRAAx] lt i r) (hu : Γ ⊢[PRAAx] lt u (Q * copies)) (hj : Γ ⊢[PRAAx] lt j (Q * copies))
    (hq : Γ ⊢[PRAAx] quo j copies ≐ entry (entry T_maps i) (quo u copies))
    (hr : Γ ⊢[PRAAx] rem j copies ≐ rem u copies) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T Q H Z_I K scale
    Γ ⊢[PRAAx] gramRow p G rI T (Q * copies) (copyMatrix p G Q H copies M)
      (copyWeights H copies (constantWeights H w_mult)) (entry E_gaps i) (copies * H) u j := by
  intro rI w_I Z_I M
  let Y := fourierTable p G rI T Q H Z_I (oppositeTable H Q K) scale
  have posp := le_trans Common.one_le_two hp.andE₁
  have data := tower_residue_fourier_data p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk inj norm perm labels
  have col_i : Γ ⊢[PRAAx] columnPartners p G rI T Q M Y (entry E_gaps i) H (entry T_maps i) := by
    have cp := data.andE₂
    unfold columnPartnerFamily at cp
    ipra_elim cp at i with [hi] using [subst_columnPartners, subst_entry]
  exact gram_row_of_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ posp hu hj hq hr data.andE₁ col_i

omit [PackedMonicCoefficients] in
/-- Contraction of `gapFamily` into `coupledTarget` inside `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`
for arbitrary common edge coefficients `Λ` in `𝒜̄` (including nilpotent coordinates). -/
theorem tower_residue_fourier_resolution
    (p G N A I a T S₀ m N_jet H Q K B_maps T_maps E_gaps Z_gap Λ r d scale w_mult Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T Q H Z_I K scale
    Γ ⊢[PRAAx] gapFamily p G rI T N_jet Q M Z_gap E_gaps Λ r d (constantWeights H w_mult) H ≐
      coupledTarget p G rI T N_jet Q Z_gap E_gaps T_maps Λ r d := by
  intro rI w_I Z_I M
  let Y := fourierTable p G rI T Q H Z_I (oppositeTable H Q K) scale
  have posp := le_trans Common.one_le_two hp.andE₁
  have hG1 := le_trans Common.one_le_two hG
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have data := tower_residue_fourier_data p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk inj norm perm labels
  have ⟨hroutes, hgrams⟩ := gram_family_of_dual_and_partners p G rI T Q M Y
    (constantWeights H w_mult) H E_gaps T_maps B_maps r perm data.andE₁ data.andE₂
  exact gap_family_coupled_resolution p G rI T N_jet Q M Z_gap E_gaps T_maps Λ r d
    (constantWeights H w_mult) H hp hG1 hrI hroutes hgrams

end TowerFourier

section LiftedSourceAndCompatibility

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem hΛ_at (φ : PTm 2) (x Λ_src Λ_dst r_g d_g i j : PTm n)
    (hΛ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r_g) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift d_g)) ⟶
        inst2 φ (entry (entry (Syn.shift (Syn.shift Λ_src)) (var 1)) (var 0)) (Syn.shift (Syn.shift x)) ≐
          entry (entry (Syn.shift (Syn.shift Λ_dst)) (var 1)) (var 0))))
    (hi : Γ ⊢[PRAAx] lt i r_g) (hj : Γ ⊢[PRAAx] lt j d_g) :
    Γ ⊢[PRAAx] inst2 φ (entry (entry Λ_src i) j) x ≐ entry (entry Λ_dst i) j := by
  have h1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.subst (fun k => var k.succ) d_g) ⟶
      inst2 φ (entry (entry (Syn.subst (fun k => var k.succ) Λ_src) (Syn.shift i)) (var 0))
        (Syn.subst (fun k => var k.succ) x) ≐
        entry (entry (Syn.subst (fun k => var k.succ) Λ_dst) (Syn.shift i)) (var 0)) := by
    ipra_elim hΛ at i with [hi] using [subst_inst2, subst_entry, Syn.subst_shift, Syn.shift_subst]
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d_g) ⟶
      inst2 φ (entry (entry (Syn.shift Λ_src) (Syn.shift i)) (var 0)) (Syn.shift x) ≐
        entry (entry (Syn.shift Λ_dst) (Syn.shift i)) (var 0)) at h1
  ipra_elim h1 at j with [hj] using [subst_inst2, subst_entry, Syn.subst_shift, Syn.shift_subst]

omit [PackedMonicCoefficients] in
/-- Transport `gapSeries` entrywise along a coefficient homomorphism between characteristic-`p`
packets `(p, F, R, S)` and `(p, J, r, s)` when the common edge-power coefficient matrices agree
entrywise under `φ`. -/
theorem jet_map_gap_series (φ : PTm 2) (p F R S J r s x N A_src A_dst E Λ_src Λ_dst r_g d_g : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom φ p F R S p J r s x)
    (hA : Γ ⊢[PRAAx] jetMap φ N x A_src ≐ A_dst)
    (hΛ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r_g) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift d_g)) ⟶
        inst2 φ (entry (entry (Syn.shift (Syn.shift Λ_src)) (var 1)) (var 0)) (Syn.shift (Syn.shift x)) ≐
          entry (entry (Syn.shift (Syn.shift Λ_dst)) (var 1)) (var 0)))) :
    Γ ⊢[PRAAx] jetMap φ N x (gapSeries p F R S N A_src E Λ_src r_g d_g) ≐
      gapSeries p J r s N A_dst E Λ_dst r_g d_g := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  unfold gapSeries
  refine jet_map_sum φ gapIndex gapIndex p F R S p J r s x N d_g _ _ hom ?_
  ipra_enter [hj] with [hp, hF, hR, hJ, hr, hom, hA, hΛ]
    using [subst_gapData, subst_jetMap, subst_coeffHom, subst_inst2, subst_entry,
      Syn.subst_shift, Syn.shift_subst, pw]
  refine (jet_map_congr φ _ _ (gap_index_at _ _ _ _ _ _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (gap_index_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  unfold gapSeriesRow
  refine jet_map_sum φ gapEdge gapEdge _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [hi] with [hp, hF, hR, hJ, hr, hom, hA, hj, hΛ]
    using [subst_gapData, subst_jetMap, subst_coeffHom, subst_inst2, subst_entry,
      Syn.subst_shift, Syn.shift_subst, pw]
  refine (jet_map_congr φ _ _ (gap_edge_at _ _ _ _ _ _ _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  unfold gapTerm
  refine (jet_map_act φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ ?_ ?_
  · refine (coeff_map_scale_of_hom φ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hp hJ hr hom).eqTrans ?_
    simp only [subst_up_shift_7d, subst_up_subst_shift_7d] at hΛ
    exact scalar_right_congr _ _ _ (hΛ_at φ _ _ _ _ _ _ _ hΛ hi hj)
  · exact (jet_map_power φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (jet_power_congr _ _ _ _ _ hA (.eqRefl _))

/-- Corollary of `tower_inclusion_residue_square`: coefficients embedded from `E = (ℤ/q)[w]/(f₀)`
at the Hensel root `W` in `𝒜'` reduce modulo `(p, X^I)` to their `residue_inclusion` images
in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`. -/
theorem tower_residue_coeff_from_E (p k F G N A D I E a S T T₀ u v S₂ s m_frob Λ_raw : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m_frob) ≐ basis p a one)
    (i j : PTm n) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (packedEval q F R S W a (entry (entry Λ_raw i) j)) xI ≐
      packedEval p G rI T wI a (entry (entry Λ_raw i) j) :=
  tower_inclusion_residue_square p k F G N A D I E a S T T₀ u v S₂ s m_frob (entry (entry Λ_raw i) j)
    hp hk hF hFD size hG hGI hI hIE ha haN hA1 high huv sepk hm hFrob

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem lt_succ_of_le_mul_7d {D G F I E a N : PTm n}
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) :
    (Γ ⊢[PRAAx] lt (succ G) N) ∧ (Γ ⊢[PRAAx] lt a N) := by
  have hGF : Γ ⊢[PRAAx] le G F :=
    le_congr hGI
      ((by ipra_ring : Γ ⊢[PRAAx] I * a + E * a ≐ (I + E) * a).eqTrans
        ((congrMul hIE (.eqRefl a)).eqTrans hFD))
      (le_add_right (I * a) (E * a))
  have hIa : Γ ⊢[PRAAx] le a G := le_congr (one_mul a) hGI (Common.mul_le_mul hI (le_refl a))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) N := lt_of_le_of_lt (Common.succ_le_succ hGF) size
  exact ⟨sizeG, lt_of_le_of_lt hIa (lt_of_le_of_lt (le_succ_self G) sizeG)⟩

/-- Lift a weighted sum `P` of source rows in `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − p U₀)` directly
across `tower_source_lift` when the residue modulo `(p, X^I)` of `P` resolves via Fourier contraction
in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` to the residue of a low word `B` in `𝒜'`. -/
theorem tower_weighted_source_lift
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H Q K B_maps T_maps E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T Q H Z_I K scale
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) Q M Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) Q Z_gap E_gaps T_maps Λ_res r d_pow) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) := by
  intro q R X P E_w
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hrI : Γ ⊢[PRAAx] lt (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) (pw p G) :=
    generator_relation_lt p G _ posp
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  have ⟨sizeG, haN⟩ := lt_succ_of_le_mul_7d hI hIE hGI hFD size
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
    ipra_enter [hi, hai] with [hd] using [subst_entry, pw]
    exact dvd_trans_all hd ((high.allOpen.wk2.impE hi).impE hai)
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have hAp := scalar_image_vanish p p G N A a posp posp selfp highp
  have topp := scalar_image_top p p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T N A a
    h2p posp selfp hG1 hrI haN (congrAp2 remF hA1 (.eqRefl p) |>.eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le posp) h2p).andE₂)
  have hom := tower_residue_hom p q F G N A D I E a S zero T U0 h2p hq hd hpred hF hFD size hG hGI hIE hAp topp
  have suppP : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) P :=
    weighted_sum_support wordMask f_src (pairT d L) q F (wordLength d L) H (constantWeights H w_mult) y_src supp_rows
  have vanishP : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) P (wordBlock d L * two) :=
    weighted_sum_vanish f_src q F (wordLength d L) H (constantWeights H w_mult) y_src (wordBlock d L * two) vanish_rows
  have normP : Γ ⊢[PRAAx] jetAdd q F (wordLength d L) (jetZero q F (wordLength d L)) P ≐ P :=
    weighted_sum_normalized f_src q F (wordLength d L) H (constantWeights H w_mult) y_src posq
  have mapP := jet_map_weighted_sum (composeBody projectBody packedEvalBody) f_src formSeriesBody
    q F R S p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T
    (pairT (pairT p F) (packedEvalData p G
      (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
    (wordLength d L) H (constantWeights H w_mult) y_src
    (familyData p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T
      (wordLength d L) Q
      (fourierTable p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T Q H
        (packedEval p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T
          (coeffPower p G (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) (pw p m_frob)) a Z_k)
        K scale)
      Z_gap E_gaps Λ_res r d_pow)
    hq hF1 hR h2p hG1 hrI hom res_rows
  have fourier := tower_residue_fourier_resolution p G N A I a T S₀ m_frob (wordLength d L) H Q K B_maps T_maps
    E_gaps Z_gap Λ_res r d_pow scale w_mult Z_k hp hG hGI hI sizeG ha hA1 highp hm_frob hH
    rootk inj norm_f perm labels
  have same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F)) P ≐
      jetMap (composeBody projectBody packedEvalBody) (wordLength d L)
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N A I (coeffZero p G))) T (basis p G one) F))
        (wordTable d L q F B) :=
    (mapP.eqTrans fourier).eqTrans res_B.eqSymm
  exact tower_source_lift p q F G N A D I E a S T U0 V S₂ d L P B W_pre k m_exp
    h2p hq hd hpred hF hFD size hG hGI hIE haN leadq high inv suppP vanishP normP other same

/-- Scalar-unit specialization of `tower_weighted_source_lift` for `U₀ = u·e₀` with `u·v ≡ 1 (mod q)`. -/
theorem tower_weighted_source_lift_scalar
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ u v S₂ d L y_src W_pre B H Q K B_maps T_maps E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T Q H Z_I K scale
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) Q M Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) Q Z_gap E_gaps T_maps Λ_res r d_pow) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let V := coeffScale q F v (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) H (constantWeights H w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) := by
  intro q U0 V R X P E_w
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have inv := monic_scalar_unit_inverse q F R S u v hq hF1 hR huv
  exact tower_weighted_source_lift f_src p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H Q K B_maps
    T_maps E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    rootk inj norm_f perm labels other res_B

end LiftedSourceAndCompatibility

#print axioms jet_map_scale_monic
#print axioms jet_map_weighted_sum
#print axioms jet_mul_act_unit
#print axioms routed_pair_at
#print axioms coupled_edge_at
#print axioms coupled_target_at
#print axioms gram_route_pair_resolution
#print axioms gap_family_coupled_resolution
#print axioms tower_residue_fourier_data
#print axioms tower_residue_fourier_gram
#print axioms tower_residue_fourier_gram_copies
#print axioms tower_residue_fourier_resolution
#print axioms jet_map_gap_series
#print axioms tower_residue_coeff_from_E
#print axioms tower_weighted_source_lift
#print axioms tower_weighted_source_lift_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
