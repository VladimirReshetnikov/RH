import IPRADerivations.Algebra.DividedPowers.ProjectedCompositions
import IPRADerivations.Algebra.DividedPowers.WeightedLeadingScalar
import IPRADerivations.Algebra.FiniteSeries.UnitCompositionVanishing
import IPRADerivations.Algebra.FiniteSeries.EvaluationLeadingOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrder

/-! # The coefficient at `p` of a square root of `−p` whose projection vanishes

Let `s` be a multiplier of a packet at precision `p^k`, fixed by the unit,
with `s·s = −p`, acting on the translated coordinate by a series `f`. Project
to a packet `(p, I, U, 0)` of width `I ≤ D` in which the projection of `s`
is zero and the generator is nilpotent. Write `F` for the projected series.

* `F` vanishes below `p` (`projected_null_speed_vanish`), so `F(F)` vanishes
  below `p²`.
* `F(F)` and the composition of the projected multiplications by `q − 1` and
  by `p` realize the same multiplier `−p`, so they agree row by row
  (`projected_width_compositions`). The multiplication by `q − 1` has linear
  row `−1`, hence the projected multiplication by `p` vanishes below `p²`
  (`vanish_of_unit_composition`).
* Its coefficient at `p²` is then a scalar `c·1` with `c² ≡ 1`
  (`prime_leading_scalar`).
* Comparing the rows `p²` of the two compositions
  (`eval_jet_leading_order`): `β·β^p = ((q − 1)·c)·1` for the coefficient `β`
  of `F` at `p`.

This is `ramified_leading_product`. The right side is a unit, so `β` is
invertible; when `β` is a scalar `b·1`, the scalar `b` is nonzero modulo `p`
(`ramified_scalar_nonzero`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product `β·β^p` of the coefficient at `p` of the projected action of a square root of
`−p` with null projection, and the scalar `c` of the multiplication by `p` at `p²`. -/
theorem ramified_leading_product (p k D I R S U d a s f m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hd : Γ ⊢[PRAAx] le (p * p + p * p + p + p) d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le two I) (hID : Γ ⊢[PRAAx] le I D) (hU : Γ ⊢[PRAAx] lt U (pw p I))
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U zero (pairT p I))
    (nilY : Γ ⊢[PRAAx] coeffPower p I U zero (basis p I one) (pw p m) ≐ coeffZero p I)
    (fixed : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) s ≐ s)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S s s ≐
      coeffScale (pw p k) D (pred (pw p k)) (coeffScalar (pw p k) D R S p))
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (null : Γ ⊢[PRAAx] inst2 projectBody s (pairT p I) ≐ coeffZero p I) :
    let c := entry (entry (scalarAction p I U zero (p * p) (inst2 projectBody a (pairT p I)) p)
      (p * p)) zero
    Γ ⊢[PRAAx] jetVanish p I (succ d) (jetMap projectBody (succ d) (pairT p I) f) p ⋏
      rem (c * c) p ≐ one ⋏
      coeffMul p I U zero (entry (jetMap projectBody (succ d) (pairT p I) f) p)
        (coeffPower p I U zero (entry (jetMap projectBody (succ d) (pairT p I) f) p) p) ≐
        coeffScalar p I U zero (pred (pw p k) * c) := by
  intro c
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have hMq : Γ ⊢[PRAAx] pw p k ≐ succ (pred (pw p k)) := Common.pos_of_one_le qpos
  have hn1 : Γ ⊢[PRAAx] le one (pred (pw p k)) := Common.le_of_lt_succ (le_congr (.eqRefl two) hMq hq)
  have hI1 := le_trans Common.one_le_two hI
  have hD1 := le_trans hI1 hID
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) hd
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans p2 hpd
  have hpp : Γ ⊢[PRAAx] le p (p * p) := le_congr (Common.mul_one_right p) (.eqRefl _) (mul_le_mul_left p pos)
  have hpd1 : Γ ⊢[PRAAx] le p d := le_trans hpp hpd
  have size : Γ ⊢[PRAAx] le p (succ d) := le_trans hpd1 (le_succ_self d)
  have size2 : Γ ⊢[PRAAx] le (p * p) (succ d) := le_trans hpd (le_succ_self d)
  have hi2 : Γ ⊢[PRAAx] lt (p * p) (succ d) := Common.lt_succ_of_le hpd
  -- the projected action vanishes below `p`
  have vanF := projected_null_speed_vanish p k D I R S U zero d a s f hp hd1 hdk hD1 hR hI1 hID hU homI
    fixed real null size
  -- the multiplications by `p` and by `q − 1`
  have realp := translated_scalar_action p k D R S d a p hp hq hD1 hR hd1 pos
  have realn := translated_scalar_action p k D R S d a (pred (pw p k)) hp hq hD1 hR hd1 hn1
  have rP := projected_width_realization p k D I R S U zero d a _ _ hp hd1 hdk hD1 hR hID homI
    (scalar_unit_fixed (pw p k) D R S p hq hD1 hR) realp
  have rN := projected_width_realization p k D I R S U zero d a _ _ hp hd1 hdk hD1 hR hID homI
    (scalar_unit_fixed (pw p k) D R S (pred (pw p k)) hq hD1 hR) realn
  have G1 := rN.andE₂.eqTrans (map_scalar_value projectBody (pw p k) D R S p I U zero (pairT p I)
    (pred (pw p k)) qpos pos homI)
  have sqn : Γ ⊢[PRAAx] coeffMul (pw p k) D R S s s ≐ coeffScalar (pw p k) D R S (pred (pw p k) * p) :=
    sq.eqTrans (Coefficients.scale_mul (pw p k) D (pred (pw p k)) p _ qpos)
  have heq2 : Γ ⊢[PRAAx] coeffMul (pw p k) D R S s s ≐
      coeffMul (pw p k) D R S (coeffScalar (pw p k) D R S (pred (pw p k))) (coeffScalar (pw p k) D R S p) :=
    sqn.eqTrans (coeff_scalar_mul (pw p k) D R S (pred (pw p k)) p hq hD1 hR).eqSymm
  have heq1 : Γ ⊢[PRAAx] coeffMul (pw p k) D R S s s ≐
      coeffMul (pw p k) D R S (coeffScalar (pw p k) D R S p) (coeffScalar (pw p k) D R S (pred (pw p k))) :=
    sqn.eqTrans ((scale_scalar_congr (pw p k) D _ (mul_comm (pred (pw p k)) p)).eqTrans
      (coeff_scalar_mul (pw p k) D R S p (pred (pw p k)) hq hD1 hR).eqSymm)
  -- the projected multiplication by `p` vanishes below `p²`
  have vanFF := eval_jet_vanish p I U zero d (succ d) _ _ p p vanF vanF size
  have comp2 := projected_composition_vanish p k D I R S U zero d a s s _ _ f f
    (scalarAction (pw p k) D R S d a (pred (pw p k))) (scalarAction (pw p k) D R S d a p) (p * p)
    hp hd1 hdk hD1 hR hI1 hID hU homI real real realn realp heq2 vanFF
  have hMp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le pos
  have predr : Γ ⊢[PRAAx] rem (pred (pw p k)) p ≐ rem (pred p) p :=
    (pred_power_rem p k h2 hk).eqTrans (Euler.rem_small h2 (Common.pred_lt hMp)).eqSymm
  have invn : Γ ⊢[PRAAx] rem (pred (pw p k) * pred (pw p k)) p ≐ one :=
    (rem_mul_congr hMp predr predr).eqTrans (pred_square_rem p h2)
  have vanP := vanish_of_unit_composition p I U zero d
    (jetMap projectBody (succ d) (pairT p I) (scalarAction (pw p k) D R S d a p))
    (jetMap projectBody (succ d) (pairT p I) (scalarAction (pw p k) D R S d a (pred (pw p k))))
    (pred (pw p k)) (pred (pw p k)) (p * p) h2 hI1 hU
    (projected_width_series_fixed p I U zero (succ d) _ h2 hI1 hU) rP.andE₁ rN.andE₁ G1 invn comp2 p2 size2
  let c0 : TableContext Γ := ⟨pw p k,D,R,S,d,hq,hD1,hR⟩
  let tI : TableContext Γ := ⟨p,I,U,zero,d,h2,hI1,hU⟩
  have mp := scalar_action_map c0 tI projectBody (pairT p I) a p homI
  dsimp only [c0,tI] at mp
  have vanS : Γ ⊢[PRAAx] jetVanish p I (succ d)
      (scalarAction p I U zero d (inst2 projectBody a (pairT p I)) p) (p * p) := by
    ipra_rw [mp] at vanP using [subst_jetVanish]
    exact vanP
  -- its coefficient at `p²` is the scalar `c`
  have lead := prime_leading_scalar p I U (inst2 projectBody a (pairT p I)) d m hp odd hI hU hd nilY vanS
  have cP : Γ ⊢[PRAAx] entry (jetMap projectBody (succ d) (pairT p I)
      (scalarAction (pw p k) D R S d a p)) (p * p) ≐ coeffScalar p I U zero c :=
    (entry_congr mp (.eqRefl _)).eqTrans lead.andE₂
  -- the rows `p²` of the two compositions
  have rows := projected_width_compositions p k D I R S U zero d a s s _ _ f f
    (scalarAction (pw p k) D R S d a p) (scalarAction (pw p k) D R S d a (pred (pw p k))) (p * p)
    hp hd1 hdk hD1 hR hI1 hID hU homI real real realp realn heq1 hpd
  have L1 := eval_jet_leading_order p I U zero d (succ d)
    (jetMap projectBody (succ d) (pairT p I) f) (jetMap projectBody (succ d) (pairT p I) f) p p
    pos pos vanF vanF hpd1 hi2
  have hi3 : Γ ⊢[PRAAx] lt ((p * p) * one) (succ d) :=
    lt_congr (Common.mul_one_right (p * p)).eqSymm (.eqRefl _) hi2
  have L2 := eval_jet_leading_order p I U zero d (succ d)
    (jetMap projectBody (succ d) (pairT p I) (scalarAction (pw p k) D R S d a p))
    (jetMap projectBody (succ d) (pairT p I) (scalarAction (pw p k) D R S d a (pred (pw p k))))
    one (p * p) pos p2 vanP rN.andE₁ hd1 hi3
  have pow1 : Γ ⊢[PRAAx] coeffPower p I U zero (entry (jetMap projectBody (succ d) (pairT p I)
      (scalarAction (pw p k) D R S d a p)) (p * p)) one ≐ coeffScalar p I U zero c :=
    (coeff_power_congr p I U zero cP (.eqRefl one)).eqTrans
      ((coeff_scalar_power p I U zero c one h2 hI1 hU).eqTrans
        (scale_scalar_congr p I _ (pw_one c)))
  have right : Γ ⊢[PRAAx] entry (evalJet p I U zero d (succ d)
      (jetMap projectBody (succ d) (pairT p I) (scalarAction (pw p k) D R S d a p))
      (jetMap projectBody (succ d) (pairT p I) (scalarAction (pw p k) D R S d a (pred (pw p k)))))
      (p * p) ≐ coeffScalar p I U zero (pred (pw p k) * c) :=
    (entry_congr (.eqRefl _) (Common.mul_one_right (p * p)).eqSymm).eqTrans
      (L2.eqTrans ((mul_pair_congr p I U zero G1 pow1).eqTrans
        (coeff_scalar_mul p I U zero (pred (pw p k)) c h2 hI1 hU)))
  exact .andI vanF (.andI lead.andE₁ (L1.eqSymm.eqTrans (rows.eqTrans right)))

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- If the coefficient `β` is the scalar `b·1`, then `b` is nonzero modulo `p`. -/
theorem ramified_scalar_nonzero (p I U q' c b β : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hU : Γ ⊢[PRAAx] lt U (pw p I))
    (hq' : Γ ⊢[PRAAx] rem (q' * q') p ≐ one) (hc : Γ ⊢[PRAAx] rem (c * c) p ≐ one)
    (hβ : Γ ⊢[PRAAx] β ≐ coeffScalar p I U zero b)
    (prod : Γ ⊢[PRAAx] coeffMul p I U zero β (coeffPower p I U zero β p) ≐
      coeffScalar p I U zero (q' * c)) :
    Γ ⊢[PRAAx] neg (rem b p ≐ zero) := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hM := Common.pos_of_one_le pos
  have left : Γ ⊢[PRAAx] coeffMul p I U zero β (coeffPower p I U zero β p) ≐
      coeffScalar p I U zero (b * pw b p) :=
    (mul_pair_congr p I U zero hβ ((coeff_power_congr p I U zero hβ (.eqRefl p)).eqTrans
      (coeff_scalar_power p I U zero b p h2 hI hU))).eqTrans (coeff_scalar_mul p I U zero b (pw b p) h2 hI hU)
  have same : Γ ⊢[PRAAx] rem (b * pw b p) p ≐ rem (q' * c) p :=
    (scalar_constant_entry p I U zero (b * pw b p) h2 hI hU).eqSymm.eqTrans
      ((entry_congr (left.eqSymm.eqTrans prod) (.eqRefl zero)).eqTrans
        (scalar_constant_entry p I U zero (q' * c) h2 hI hU))
  have one_rem : Γ ⊢[PRAAx] rem one p ≐ one := (Division.div_mod_of_lt hM h2).andE₂
  have unit : Γ ⊢[PRAAx] rem ((q' * c) * (q' * c)) p ≐ one :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] (q' * c) * (q' * c) ≐ (q' * q') * (c * c)) (.eqRefl p)).eqTrans
      ((rem_mul_congr hM (hq'.eqTrans one_rem.eqSymm) (hc.eqTrans one_rem.eqSymm)).eqTrans
        ((congrAp2 remF (one_mul one) (.eqRefl p)).eqTrans one_rem))
  refine .impI ?_
  have z : (rem b p ≐ zero) :: Γ ⊢[PRAAx] rem (b * pw b p) p ≐ zero :=
    dvd_mul' hM.wk (pw b p) Prf.hyp0
  have nz := nonzero_of_square_one p (q' * c) pos unit
  exact nz.wk.impE (same.wk.eqSymm.eqTrans z)

#print axioms ramified_leading_product
#print axioms ramified_scalar_nonzero

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
