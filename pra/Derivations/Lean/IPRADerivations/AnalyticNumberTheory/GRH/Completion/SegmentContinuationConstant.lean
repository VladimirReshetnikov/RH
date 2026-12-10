import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundHeaded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartRegular

/-!
# The constant of the one-sided bound at a mesh point, fixed before the mesh

The conclusion of `SegmentContinuationCentre.combined_centre_upper_of_lower` is
`upper (re Σ_u(c)) (re Σ_t(c)) (upperNum …) (upperDen …)` with

    `upperNum/upperDen = (E₁·ld/ll + E₂ + Bc + Bm)·kv/kl`

(`PositivityBoundAbstract`), `E₁ = E1n/E1d` the agreement error, `ll/ld` the lower bound of the
anchor value, `E₂ = E2n/E2d = A/(e·J^(d+1))` the truncation error of the germ, `Bc = Bcn/Bcd` the
bound of the regular part, `Bm = Bmn/Bmd` the bound of the negative half of the head and
`kv/kl = fn/fd`. This module is arithmetic of natural-number terms (arbitrary terms, arbitrary
context).

## The payments

* (p1) `E1n·ld ≤ E1d·ll`: the agreement error against the lower bound of the anchor value,
  `E₁·ld/ll ≤ 1`;
* (p2) `E2n ≤ E2d`: the truncation error of the germ, `A/(e·J^(d+1)) ≤ 1`.

## Results

With `paidNum Bcn′ Bcd′ Bmn′ Bmd′ kv = (2·(Bcd′·Bmd′) + Bcn′·Bmd′ + Bmn′·Bcd′)·kv` and
`paidDen Bcd′ Bmd′ kl = Bcd′·Bmd′·kl`, that is `paidNum/paidDen = (2 + Bc′ + Bm′)·kv/kl`:

* `paid_le`: under (p1), (p2), `Bc ≤ Bc′` (`Bcn·Bcd′ ≤ Bcn′·Bcd`) and `Bm ≤ Bm′`
  (`Bmn·Bmd′ ≤ Bmn′·Bmd`): `upperNum·paidDen ≤ paidNum·upperDen`;
* `upper_den_positive`, `paid_den_positive`: `1 ≤ upperDen`, `1 ≤ paidDen`;
* `paid_upper`: **the weakening** `upper a b (upperNum …) (upperDen …)` to
  `upper a b (paidNum …) (paidDen …)`;
* `headed_error_payment`: (p1) for the error `E₁ = 2^-p + d·Af·AhT/2^(d+1)` of
  `PositivityBoundHeaded.headed_centre_upper` from two half payments, one by the last precision
  and one by the last degree: `2·ld ≤ 2^p·ll` and `2·(d·(Af·AhT)·ld) ≤ 2^(d+1)·ll`.

The regular part (`ExplicitPartRegular.regularNum/regularDen` with the separations `e₀/F₀` from
`0`, `g/S` from `1`, `eb/Fb` from the barrier):

* `regular_ratio`: **the bound depends on `S` and `g` only through an upper bound of the ratio
  `S/g`**: if `S ≤ N₁·g` then `regular(…, g, S, …) ≤ regular(…, 1, N₁, …)`, cleared:
  `regularNum(g, S)·regularDen(1) ≤ regularNum(1, N₁)·regularDen(g)`;
* `regular_upper`: `paid_upper` with `Bc′ = regular(…, 1, N₁, …)`, i.e. the constant

      `(2 + Kn·Fb/(Kd·eb) + fv·F₀·N₁/(fl·e₀) + kn·N₁/kd + Bm′)·kv/kl`.

The mesh of `RealSegmentMesh.mesh_start`, `S = (N+1)·r`, `a₀ = N·r` (first point `1 − 1/(N+1)`,
refinement `r`, gap `g = r`):

* `start_gap`: `a₀ + r ≤ S`; `start_ratio`: `S ≤ (N+1)·r`, so `N₁ = N + 1` in `regular_ratio`
  whatever the refinement `r`; `start_positive`: `1 ≤ S`;
* `start_cut`: `S + 2·Nm ≤ 2·a₀` (the last point is at least `1/2`) from `r + 2·Nm ≤ N·r`;
  `start_range`: `a₀ ≤ 4·S`; `start_steps`: `Nm ≤ S`; `cut_half`: the hypothesis `cut` of the
  explicit part at `A₀/B₀ = 1/2` is the hypothesis `cut` of the real segment;
* `refined_mesh`, `refined_factor`: **the choice `S = 2·t·(Gn+1)` of
  `RealSegmentCut.real_segment_margin_explicit` (hypothesis `eS`) together with `S = (N+1)·r`
  needs `(N+1)·r = 2·t·(Gn+1)`**; it holds for `r = 2·t′·(Gn+1)`, `t = (N+1)·t′`, and the lower
  bound `512·X ≤ t` of `t` follows from `512·X ≤ t′`.

Not proved here: the payments (p1), (p2) (resp. the two half payments), the comparisons
`Bc ≤ Bc′`, `Bm ≤ Bm′`, positivity of the denominators, and the shape of the mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationConstant

open_ipra
open LeanProofs.IPRA.Analysis
open RationalValueBounds (upper upper_mono)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open AgreementEndpointCentre (lastPrecision)
open HeadGermCentre (lastDegree)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen)
open ExplicitPartRegular (regularNum regularDen regular_den_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The payments -/

/-- The numerator of `(2 + Bc + Bm)·kv/kl`. -/
abbrev paidNum (Bcn Bcd Bmn Bmd kv : PTm n) : PTm n := (two*(Bcd*Bmd)+Bcn*Bmd+Bmn*Bcd)*kv

/-- The denominator of `(2 + Bc + Bm)·kv/kl`. -/
abbrev paidDen (Bcd Bmd kl : PTm n) : PTm n := Bcd*Bmd*kl

/-- **The paid constant**: `(E₁·ld/ll + E₂ + Bc + Bm)·kv/kl ≤ (2 + Bc′ + Bm′)·kv/kl` under the two
payments `E₁·ld/ll ≤ 1`, `E₂ ≤ 1` and `Bc ≤ Bc′`, `Bm ≤ Bm′`, cleared. -/
theorem paid_le (E1n E1d ll ld Bmn Bmd E2n E2d kl kv Bcn Bcd Bcn' Bcd' Bmn' Bmd' : PTm n)
    (p1 : Γ ⊢[PRAAx] le (E1n*ld) (E1d*ll)) (p2 : Γ ⊢[PRAAx] le E2n E2d)
    (hBc : Γ ⊢[PRAAx] le (Bcn*Bcd') (Bcn'*Bcd)) (hBm : Γ ⊢[PRAAx] le (Bmn*Bmd') (Bmn'*Bmd)) :
    Γ ⊢[PRAAx] le
      (upperNum E1n E1d ll ld Bmn Bmd E2n E2d kv Bcn Bcd*paidDen Bcd' Bmd' kl)
      (paidNum Bcn' Bcd' Bmn' Bmd' kv*upperDen E1d ll Bmd E2d kl Bcd) := by
  ipra_le 𝔞 kv * 𝔞 kl *
    (sl p1 * (𝔞 E2d * 𝔞 Bcd * 𝔞 Bmd * 𝔞 Bcd' * 𝔞 Bmd') +
      sl p2 * (𝔞 E1d * 𝔞 ll * 𝔞 Bcd * 𝔞 Bmd * 𝔞 Bcd' * 𝔞 Bmd') +
      sl hBc * (𝔞 Bmd' * 𝔞 E1d * 𝔞 ll * 𝔞 E2d * 𝔞 Bmd) +
      sl hBm * (𝔞 Bcd' * 𝔞 E1d * 𝔞 ll * 𝔞 E2d * 𝔞 Bcd))

theorem upper_den_positive (E1d ll Bmd E2d kl Bcd : PTm n) (hE1 : Γ ⊢[PRAAx] le one E1d)
    (hll : Γ ⊢[PRAAx] le one ll) (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d)
    (hkl : Γ ⊢[PRAAx] le one kl) (hBc : Γ ⊢[PRAAx] le one Bcd) :
    Γ ⊢[PRAAx] le one (upperDen E1d ll Bmd E2d kl Bcd) :=
  positive_product _ _
    (positive_product _ _ (positive_product _ _ hE1 hll)
      (positive_product _ _ (positive_product _ _ hE2 hBc) hBm))
    hkl

theorem paid_den_positive (Bcd Bmd kl : PTm n) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (hBm : Γ ⊢[PRAAx] le one Bmd) (hkl : Γ ⊢[PRAAx] le one kl) :
    Γ ⊢[PRAAx] le one (paidDen Bcd Bmd kl) :=
  positive_product _ _ (positive_product _ _ hBc hBm) hkl

/-- **The one-sided bound with the paid constant**: from
`a ≤ b + (E₁·ld/ll + E₂ + Bc + Bm)·kv/kl` to `a ≤ b + (2 + Bc′ + Bm′)·kv/kl`. -/
theorem paid_upper (a b E1n E1d ll ld Bmn Bmd E2n E2d kl kv Bcn Bcd Bcn' Bcd' Bmn' Bmd' : PTm n)
    (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll)
    (hBmd : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d)
    (hkl : Γ ⊢[PRAAx] le one kl) (hBcd : Γ ⊢[PRAAx] le one Bcd)
    (p1 : Γ ⊢[PRAAx] le (E1n*ld) (E1d*ll)) (p2 : Γ ⊢[PRAAx] le E2n E2d)
    (hBc : Γ ⊢[PRAAx] le (Bcn*Bcd') (Bcn'*Bcd)) (hBm : Γ ⊢[PRAAx] le (Bmn*Bmd') (Bmn'*Bmd))
    (up : Γ ⊢[PRAAx] upper a b (upperNum E1n E1d ll ld Bmn Bmd E2n E2d kv Bcn Bcd)
      (upperDen E1d ll Bmd E2d kl Bcd)) :
    Γ ⊢[PRAAx] upper a b (paidNum Bcn' Bcd' Bmn' Bmd' kv) (paidDen Bcd' Bmd' kl) :=
  upper_mono a b _ _ _ _ (upper_den_positive E1d ll Bmd E2d kl Bcd hE1 hll hBmd hE2 hkl hBcd) up
    (paid_le E1n E1d ll ld Bmn Bmd E2n E2d kl kv Bcn Bcd Bcn' Bcd' Bmn' Bmd' p1 p2 hBc hBm)

/-- **The payment (p1) for the error of `headed_centre_upper`**, `E₁ = 2^-p + d·Af·AhT/2^(d+1)`,
from a payment by the last precision, `2·ld ≤ 2^p·ll`, and a payment by the last degree,
`2·(d·(Af·AhT)·ld) ≤ 2^(d+1)·ll`. -/
theorem headed_error_payment (T P : PTm 1) (x Af AhT ll ld : PTm n)
    (hp : Γ ⊢[PRAAx] le (two*ld) (unit (lastPrecision T P x)*ll))
    (hd : Γ ⊢[PRAAx] le (two*(lastDegree T P x*(Af*AhT)*ld))
      (unit (succ (lastDegree T P x))*ll)) :
    Γ ⊢[PRAAx] le (headedErrorNum T P x Af AhT*ld) (headedErrorDen T P x*ll) := by
  have e := natEq (add_monus' (Γ := Γ) (lastDegree T P x) (lastDegree T P x))
  have h2 : Γ ⊢[PRAAx] le (two*(headedErrorNum T P x Af AhT*ld))
      (two*(headedErrorDen T P x*ll)) := by
    ipra_le 𝔞 (unit (succ (lastDegree T P x))) * sl hp + 𝔞 (unit (lastPrecision T P x)) * sl hd
      with 2 * 𝔞 (Af*AhT) * 𝔞 (unit (lastPrecision T P x)) * 𝔞 ld * e
  exact Common.mul_cancel_le Common.one_le_two h2

/-! ### The regular part: the ratio `S/g` -/

/-- **The bound of the regular part depends on the mesh only through the ratio `S/g`**: for
`S ≤ N₁·g`, `regular(…, g, S, …) ≤ regular(…, 1, N₁, …)`, cleared. -/
theorem regular_ratio (Kn Kd kn kd fl fv e0 F0 g S eb Fb N1 : PTm n)
    (h : Γ ⊢[PRAAx] le S (N1*g)) :
    Γ ⊢[PRAAx] le
      (regularNum Kn Kd kn kd fl fv e0 F0 g S eb Fb*regularDen Kd kd fl e0 one eb)
      (regularNum Kn Kd kn kd fl fv e0 F0 one N1 eb Fb*regularDen Kd kd fl e0 g eb) := by
  ipra_le sl h * 𝔞 g * 𝔞 Kd * 𝔞 eb * 𝔞 fl * 𝔞 e0 * 𝔞 kd *
    (𝔞 fv * 𝔞 F0 * 𝔞 Kd * 𝔞 eb * 𝔞 kd + 𝔞 kn * 𝔞 Kd * 𝔞 eb * 𝔞 fl * 𝔞 e0)

/-- **The one-sided bound with the constant fixed before the mesh**: the regular part with the
separations `e₀/F₀`, `g/S`, `eb/Fb` and `S ≤ N₁·g`, the two payments and `Bm ≤ Bm′` give

    `a ≤ b + (2 + Kn·Fb/(Kd·eb) + fv·F₀·N₁/(fl·e₀) + kn·N₁/kd + Bm′)·kv/kl`. -/
theorem regular_upper
    (a b E1n E1d ll ld Bmn Bmd E2n E2d kl kv Kn Kd kn kd fl fv e0 F0 g S eb Fb N1 Bmn' Bmd' :
      PTm n)
    (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll)
    (hBmd : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d)
    (hkl : Γ ⊢[PRAAx] le one kl)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl)
    (he0 : Γ ⊢[PRAAx] le one e0) (hg : Γ ⊢[PRAAx] le one g) (heb : Γ ⊢[PRAAx] le one eb)
    (p1 : Γ ⊢[PRAAx] le (E1n*ld) (E1d*ll)) (p2 : Γ ⊢[PRAAx] le E2n E2d)
    (hratio : Γ ⊢[PRAAx] le S (N1*g)) (hBm : Γ ⊢[PRAAx] le (Bmn*Bmd') (Bmn'*Bmd))
    (up : Γ ⊢[PRAAx] upper a b
      (upperNum E1n E1d ll ld Bmn Bmd E2n E2d kv (regularNum Kn Kd kn kd fl fv e0 F0 g S eb Fb)
        (regularDen Kd kd fl e0 g eb))
      (upperDen E1d ll Bmd E2d kl (regularDen Kd kd fl e0 g eb))) :
    Γ ⊢[PRAAx] upper a b
      (paidNum (regularNum Kn Kd kn kd fl fv e0 F0 one N1 eb Fb) (regularDen Kd kd fl e0 one eb)
        Bmn' Bmd' kv)
      (paidDen (regularDen Kd kd fl e0 one eb) Bmd' kl) :=
  paid_upper a b E1n E1d ll ld Bmn Bmd E2n E2d kl kv _ _ _ _ Bmn' Bmd' hE1 hll hBmd hE2 hkl
    (regular_den_positive Kd kd fl e0 g eb hKd hkd hfl he0 hg heb) p1 p2
    (regular_ratio Kn Kd kn kd fl fv e0 F0 g S eb Fb N1 hratio) hBm up

/-! ### The mesh `S = (N+1)·r`, `a₀ = N·r` -/

section Start

variable (S a0 N r : PTm n)

/-- `a₀ + r ≤ S`: the gap of the first mesh point `1 − 1/(N+1)` from `1` is `r/S`. -/
theorem start_gap (eS : Γ ⊢[PRAAx] S ≐ succ N*r) (ea : Γ ⊢[PRAAx] a0 ≐ N*r) :
    Γ ⊢[PRAAx] le (a0+r) S := by
  have eS' := natEq eS
  have ea' := natEq ea
  ipra_le (0 : Groth (Q Γ)) with eS' - ea'

/-- `S ≤ (N+1)·r`: the ratio `S/g` of the mesh with the gap `g = r` is `N + 1`, whatever the
refinement `r`. -/
theorem start_ratio (eS : Γ ⊢[PRAAx] S ≐ succ N*r) : Γ ⊢[PRAAx] le S (succ N*r) :=
  le_congr (.eqRefl _) eS (le_refl S)

/-- `1 ≤ S` for `1 ≤ r`. -/
theorem start_positive (hr : Γ ⊢[PRAAx] le one r) (eS : Γ ⊢[PRAAx] S ≐ succ N*r) :
    Γ ⊢[PRAAx] le one S := by
  have eS' := natEq eS
  ipra_le 𝔞 N * 𝔞 r + sl hr with eS'

/-- `S + 2·Nm ≤ 2·a₀` (the last mesh point `(a₀ − Nm)/S` is at least `1/2`) from
`r + 2·Nm ≤ N·r`. -/
theorem start_cut (Nm : PTm n) (eS : Γ ⊢[PRAAx] S ≐ succ N*r) (ea : Γ ⊢[PRAAx] a0 ≐ N*r)
    (h : Γ ⊢[PRAAx] le (r+two*Nm) (N*r)) : Γ ⊢[PRAAx] le (S+two*Nm) (two*a0) := by
  have eS' := natEq eS
  have ea' := natEq ea
  ipra_le sl h with 2 * ea' - eS'

/-- `a₀ ≤ 4·S`. -/
theorem start_range (eS : Γ ⊢[PRAAx] S ≐ succ N*r) (ea : Γ ⊢[PRAAx] a0 ≐ N*r) :
    Γ ⊢[PRAAx] le a0 (num 4*S) := by
  have eS' := natEq eS
  have ea' := natEq ea
  ipra_le 3 * 𝔞 N * 𝔞 r + 4 * 𝔞 r with 4 * eS' - ea'

/-- `Nm ≤ S` from `r + 2·Nm ≤ N·r`. -/
theorem start_steps (Nm : PTm n) (eS : Γ ⊢[PRAAx] S ≐ succ N*r)
    (h : Γ ⊢[PRAAx] le (r+two*Nm) (N*r)) : Γ ⊢[PRAAx] le Nm S := by
  have eS' := natEq eS
  ipra_le sl h + 2 * 𝔞 r + 𝔞 Nm with eS'

end Start

/-- The hypothesis `cut` of the explicit part at `A₀/B₀ = 1/2` from the hypothesis `cut` of the
real segment. -/
theorem cut_half (S a0 Nm : PTm n) (cut : Γ ⊢[PRAAx] le (S+two*Nm) (two*a0)) :
    Γ ⊢[PRAAx] le (one*S+two*Nm) (two*a0) :=
  le_congr (congrAdd (one_mul S).eqSymm (.eqRefl _)) (.eqRefl _) cut

/-- **The refinement for which `S = (N+1)·r` is the mesh `S = 2·t·(Gn+1)` of the margin**:
`r = 2·t′·(Gn+1)` gives `S = 2·((N+1)·t′)·(Gn+1)`. -/
theorem refined_mesh (S N r t' Gn : PTm n) (er : Γ ⊢[PRAAx] r ≐ two*(t'*succ Gn))
    (eS : Γ ⊢[PRAAx] S ≐ succ N*r) : Γ ⊢[PRAAx] S ≐ two*(succ N*t'*succ Gn) :=
  (eS.eqTrans (congrMul (.eqRefl _) er)).eqTrans (by ipra_ring)

/-- The lower bound of `t = (N+1)·t′` from that of `t′`. -/
theorem refined_factor (X N t' : PTm n) (ht : Γ ⊢[PRAAx] le (num 512*X) t') :
    Γ ⊢[PRAAx] le (num 512*X) (succ N*t') := by
  ipra_le sl ht + 𝔞 N * 𝔞 t'

#print axioms paid_le
#print axioms paid_upper
#print axioms headed_error_payment
#print axioms regular_ratio
#print axioms regular_upper
#print axioms start_gap
#print axioms start_ratio
#print axioms start_positive
#print axioms start_cut
#print axioms start_range
#print axioms start_steps
#print axioms cut_half
#print axioms refined_mesh
#print axioms refined_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationConstant
