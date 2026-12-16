import IPRADerivations.Algebra.FiniteSeries.PrimeSquareVanishing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitivePower

/-! # A series commuting with a primitive residue vanishes below the prime

Work over coefficients modulo a prime `q`. Let `f` be a normalized series
whose constant and linear rows vanish, and suppose that `f` commutes, row by
row, with a series `G` without constant term whose linear row is `g·1` for
the primitive residue `g`. Then `f` vanishes below `q`
(`seed_vanish_below_prime`).

By induction over the rows `2 ≤ m < q`: if `f` vanishes below `m`, the
lowest-row identity (`commuting_lowest_row`) gives `g^m·f_m = g·f_m`, and
`g^m ≢ g` for these `m` (`primitive_power_ne`), so the scalar cancels
(`scale_cancel_prime`).

This applies to the reduction of an action whose multiplier reduces to zero,
for example a uniformizer: its linear row vanishes, and it commutes with the
multiplication by the primitive residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primitiveSeed subst_primitiveSeed primitive_power_ne rem_eq_of_dvd_opposite)
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at same_through_induct)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Row `m` with `2 ≤ m < q` vanishes by commutation with the primitive residue. -/
theorem seed_row_zero (q F R S d f G m : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fixm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry f m) ≐ entry f m)
    (hv : Γ ⊢[PRAAx] jetVanish q F (succ d) f m) (hG : Γ ⊢[PRAAx] jetVanish q F (succ d) G one)
    (G1 : Γ ⊢[PRAAx] entry G one ≐ coeffScalar q F R S (primitiveSeed q))
    (comm : Γ ⊢[PRAAx] commuteRows q F R S d f G)
    (hm2 : Γ ⊢[PRAAx] le two m) (hmd : Γ ⊢[PRAAx] le m d) (hmq : Γ ⊢[PRAAx] lt m q) :
    Γ ⊢[PRAAx] entry f m ≐ coeffZero q F := by
  have h2 := hq.andE₁
  have pos := le_trans Common.one_le_two h2
  have hm1 := le_trans Common.one_le_two hm2
  let g := primitiveSeed q
  let u := coeffUnit q F R S
  let X := entry f m
  have low := commuting_lowest_row q F R S d f G m h2 hF hR hd hv hG hm1 hmd
    (commute_rows_at q F R S d f G m comm hmd)
  have fixr : Γ ⊢[PRAAx] coeffMul q F R S X u ≐ X := (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans fixm
  have lhs : Γ ⊢[PRAAx] coeffMul q F R S X (coeffPower q F R S (entry G one) m) ≐
      coeffScale q F (pw g m) X :=
    (mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_power_congr _ _ _ _ G1 (.eqRefl _)).eqTrans
      (coeff_scalar_power _ _ _ _ _ _ h2 hF hR))).eqTrans
      ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ fixr))
  have rhs : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S (entry G one) u) X ≐ coeffScale q F g X :=
    (mul_pair_congr _ _ _ _ ((mul_pair_congr _ _ _ _ G1 (.eqRefl _)).eqTrans
      ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
        (scalar_right_congr _ _ _ (unit_square _ _ _ _ h2 hF hR)))) (.eqRefl _)).eqTrans
      ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ fixm))
  have ne : Γ ⊢[PRAAx] neg (dvd q (pw g m + pred q * g)) := by
    refine .impI ?_
    have same := rem_eq_of_dvd_opposite q (pw g m) g pos.wk Prf.hyp0
    exact (primitive_power_ne q m hq hm2 hmq).wk.impE same
  exact scale_cancel_prime q F (pw g m) g X hq (scale_one_of_fixed _ _ _ _ _ pos fixm) ne
    (lhs.eqSymm.eqTrans (low.eqTrans rhs))

/-- A normalized series with vanishing constant and linear rows that commutes with a series of
linear row the primitive residue vanishes below the prime. -/
theorem seed_vanish_below_prime (q F R S d f G : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) f ≐ f)
    (f1 : Γ ⊢[PRAAx] jetVanish q F (succ d) f two)
    (hG : Γ ⊢[PRAAx] jetVanish q F (succ d) G one)
    (G1 : Γ ⊢[PRAAx] entry G one ≐ coeffScalar q F R S (primitiveSeed q))
    (commG : Γ ⊢[PRAAx] commuteRows q F R S d f G)
    (size : Γ ⊢[PRAAx] le q (succ d)) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) f q := by
  have pos := le_trans Common.one_le_two hq.andE₁
  have hM : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le pos
  have h1N : Γ ⊢[PRAAx] lt one (succ d) := Common.succ_le_succ hd
  have row1 : Γ ⊢[PRAAx] entry f one ≐ coeffZero q F :=
    jet_vanish_at _ _ _ _ _ _ f1 h1N (le_refl _)
  have through : Γ ⊢[PRAAx] sameThrough f (jetZero q F (succ d)) (pred q) := by
    refine same_through_induct _ _ _ ?_ ?_
    · have z := jet_vanish_at _ _ _ _ _ _ f1 (Common.lt_succ_of_le (zero_le d)) (zero_lt_succ one)
      exact z.eqTrans (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le d))).eqSymm
    · ipra_enter [hi,hs] with [hq,hF,hR,hd,fix,row1,hG,G1,commG,size,hM] using
        [subst_sameThrough,subst_jetZero,subst_entry,subst_jetVanish,subst_jetAct,
        subst_coeffUnit,subst_commuteRows,subst_coeffScalar,subst_primitiveSeed,
        subst_coeffZero,subst_prime,pw,ConciseIPRA.PTm.subst_succ]
      ipra_scope i sh Δ shifting [q,F,R,S,d,f,G]
      have hv := vanish_of_same_through _ _ _ _ _ hs
      have hmq : Δ ⊢[PRAAx] lt (succ i) q' := le_congr (.eqRefl _) hM.eqSymm (Common.succ_le_succ hi)
      have hmd : Δ ⊢[PRAAx] le (succ i) d' := Common.le_of_lt_succ (lt_of_lt_of_le hmq size)
      have hmN : Δ ⊢[PRAAx] lt (succ i) (succ d') := Common.lt_succ_of_le hmd
      have fixm : Δ ⊢[PRAAx] coeffMul q' F' R' S' (coeffUnit q' F' R' S') (entry f' (succ i)) ≐
          entry f' (succ i) :=
        (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr fix (.eqRefl (succ i)))
      have zero_row : Δ ⊢[PRAAx] entry f' (succ i) ≐ coeffZero q' F' := by
        ipra_cases (zero_or_succ i) as [z,s] with
          [hq,hF,hR,hd,fixm,row1,hG,G1,commG,hv,hmq,hmd]
        · exact (entry_congr (.eqRefl _) (congrSucc z)).eqTrans row1
        · have hm2 : _ ⊢[PRAAx] le two (succ i) := Common.succ_le_succ (Common.one_le_of_pos s)
          exact seed_row_zero q' F' R' S' d' f' G' (succ i) hq hF hR hd fixm hv hG G1 commG hm2 hmd hmq
      exact zero_row.eqTrans (jet_zero_at _ _ _ _ hmN).eqSymm
  exact jet_vanish_mono _ _ _ _ _ _ (vanish_of_same_through _ _ _ _ _ through)
    (le_congr (.eqRefl _) hM (le_refl _))

#print axioms seed_row_zero
#print axioms seed_vanish_below_prime

end LeanProofs.IPRA.Algebra.FiniteSeries
