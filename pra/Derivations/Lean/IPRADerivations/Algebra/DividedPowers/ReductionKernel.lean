import IPRADerivations.Algebra.DividedPowers.ReductionSameTables
import IPRADerivations.Algebra.FiniteSeries.ExactQuotient
import IPRADerivations.Algebra.FiniteSeries.ProjectModulus
import IPRADerivations.Foundations.RadixInsert

/-! # The kernel of the reduction of the modulus of a table ring

Let `(q, F, R, S)` be a monic packet and `Q` a divisor of `q`. The reduction
map of table rings is onto (`reductionMap_surjective`). Its kernel consists of
the tables that are `Q` times a table: if the class of `Y` is zero modulo `Q`
at the length `i`, then at that length `Y` has the class of
`jetScale q F i Q (reductionCofactor q Q F i Y)` (`reduction_kernel`).

The quotient is explicit. Each entry of `Y` is first reduced modulo `q`; its
coordinates are then divisible by `Q`, because the entry is zero modulo `Q`
and `Q` divides `q`; and `reductionCofactor` divides every coordinate by `Q`
(`quotientVector`). No inverse of `Q` is used.

`kernel_vector` is the statement for one coefficient vector: a vector that the
unit of the packet modulo `Q` sends to zero is, after reduction modulo `q`,
`Q` times its coordinatewise quotient.

Conversely `Q` times any table reduces to zero (`reduction_scale_zero`), so
the kernel is exactly the set of multiples of `Q` (`reduction_kernel_iff`).
With `reductionMap_surjective` this identifies the table ring modulo `Q` with
the quotient of the table ring modulo `q` by `Q`, at equal lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_of_eq')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A vector whose reduction modulo `Q` is the reduction of the zero vector has coordinates
divisible by `Q`. -/
private theorem coordinate_divisible (Q F A l : PTm n) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] scalarVector Q F one A ≐ scalarVector Q F one (digitRows Q F zero)) :
    Γ ⊢[PRAAx] dvd Q (entry A l) := by
  have z : Γ ⊢[PRAAx] entry (digitRows Q F zero) l ≐ zero :=
    (digit_rows_at Q zero hl).eqTrans (digit_zero Q l)
  have e := (scalar_vector_at Q F one A l hl).eqSymm.eqTrans
    ((entry_congr h (.eqRefl l)).eqTrans (scalar_vector_at Q F one (digitRows Q F zero) l hl))
  exact (congrAp2 remF (one_mul (entry A l)) (.eqRefl Q)).eqSymm.eqTrans
    (e.eqTrans ((congrAp2 remF ((congrMul (.eqRefl one) z).eqTrans (mul_zero one))
      (.eqRefl Q)).eqTrans (rem_zero Q)))

private theorem scaled_coordinate_zero (q Q F z M l : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hQ : Γ ⊢[PRAAx] le one Q) (factor : Γ ⊢[PRAAx] q ≐ Q * M) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (scalarVector Q F one (scalarVector q F Q z)) l ≐
      entry (scalarVector Q F one (digitRows Q F zero)) l := by
  have posQ := Common.pos_of_one_le hQ
  have lhs : Γ ⊢[PRAAx] entry (scalarVector Q F one (scalarVector q F Q z)) l ≐ zero :=
    (project_at Q F _ l hl).eqTrans
      ((congrAp2 remF (scalar_vector_at q F Q z l hl) (.eqRefl Q)).eqTrans
        ((Division.rem_rem_of_mul posQ (Common.pos_of_one_le hq) factor).eqTrans
          (dvd_of_eq' posQ (w := entry z l) (.eqRefl _))))
  have rhs : Γ ⊢[PRAAx] entry (scalarVector Q F one (digitRows Q F zero)) l ≐ zero :=
    (project_at Q F _ l hl).eqTrans
      ((congrAp2 remF ((digit_rows_at Q zero hl).eqTrans (digit_zero Q l)) (.eqRefl Q)).eqTrans
        (rem_zero Q))
  exact lhs.eqTrans rhs.eqSymm

/-- `Q` times a vector modulo `q = Q·M` is zero modulo `Q`. -/
private theorem scaled_vector_zero (q Q F z M : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hQ : Γ ⊢[PRAAx] le one Q) (factor : Γ ⊢[PRAAx] q ≐ Q * M) :
    Γ ⊢[PRAAx] scalarVector Q F one (scalarVector q F Q z) ≐
      scalarVector Q F one (digitRows Q F zero) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hQ,factor] using [subst_scalarVector,subst_digitRows,subst_entry]
  exact scaled_coordinate_zero _ _ _ _ _ _ hq hQ factor hl

section Quotient

variable [Coefficients]

private def reductionCofactorBody : PTm 2 :=
  quotientVector (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (coeffScale (fstT (fstT (var 1))) (fstT (sndT (var 1))) one
      (entry (sndT (sndT (var 1))) (var 0)))

/-- The table whose entries are the coordinatewise quotients by `Q` of the entries of `Y` reduced
modulo `q`. -/
def reductionCofactor (q Q F N Y : PTm n) :=
  sequence reductionCofactorBody N (pairT (pairT q Q) (pairT F Y))
omit [Coefficients] in
ipra_subst reductionCofactor [subst_sequence,subst_pairT]

theorem reduction_cofactor_at (q Q F N Y j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (reductionCofactor q Q F N Y) j ≐
      quotientVector Q F (coeffScale q F one (entry Y j)) := by
  refine (sequence_decode reductionCofactorBody hj).eqTrans ?_
  ipra_eval [reductionCofactorBody,subst_quotientVector,subst_coeffScale,subst_entry]

end Quotient

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients]

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- A vector that the unit of the packet modulo `Q` sends to zero is, after reduction modulo `q`,
`Q` times its coordinatewise quotient by `Q`. -/
theorem kernel_vector (q Q F Rb T y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hQ : Γ ⊢[PRAAx] le two Q) (hF : Γ ⊢[PRAAx] le one F) (hRb : Γ ⊢[PRAAx] lt Rb (pw Q F))
    (dv : Γ ⊢[PRAAx] dvd Q q)
    (hz : Γ ⊢[PRAAx] coeffMul Q F Rb T (coeffUnit Q F Rb T) y ≐
      coeffMul Q F Rb T (coeffUnit Q F Rb T) (coeffZero Q F)) :
    Γ ⊢[PRAAx] coeffScale q F Q (quotientVector Q F (coeffScale q F one y)) ≐
      coeffScale q F one y := by
  have posQ := le_trans Common.one_le_two hQ
  have E0 : Γ ⊢[PRAAx] coeffScale Q F one y ≐ coeffScale Q F one (coeffZero Q F) :=
    (monic_unit_action Q F Rb T y hQ hF hRb).eqSymm.eqTrans
      (hz.eqTrans (monic_unit_action Q F Rb T _ hQ hF hRb))
  have factor := eq_of_dvd' (Common.pos_of_one_le posQ) dv
  have one_one : Γ ⊢[PRAAx] coeffScale q F (one * one) y ≐ coeffScale q F one y := by
    ipra_rw [one_mul one] using [subst_coeffScale]
  have norm0 := (scale_mul q F one one y hq).eqTrans one_one
  simp only [coordinate_scale, coordinate_zero] at E0 norm0 ⊢
  have E1 : Γ ⊢[PRAAx] scalarVector Q F one (scalarVector q F one y) ≐
      scalarVector Q F one (digitRows Q F zero) :=
    (shrink_scalar_modulus Q q F F y _ posQ hq factor (le_refl F)).eqTrans E0
  have divisible : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      dvd (Syn.shift Q) (entry (Syn.shift (scalarVector q F one y)) (var 0))) := by
    ipra_enter [hl] with [E1] using [subst_scalarVector,subst_digitRows,dvd]
    exact coordinate_divisible _ _ _ _ hl E1
  exact exact_vector_quotient q F Q _ posQ norm0 divisible

omit [ModularCoefficients] [PackedMonicCoefficients] in
private theorem kernel_row (q Q F Rb T i Y j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hQ : Γ ⊢[PRAAx] le two Q) (hF : Γ ⊢[PRAAx] le one F) (hRb : Γ ⊢[PRAAx] lt Rb (pw Q F))
    (dv : Γ ⊢[PRAAx] dvd Q q) (hj : Γ ⊢[PRAAx] lt j i)
    (red : Γ ⊢[PRAAx] jetAct Q F Rb T i (coeffUnit Q F Rb T) Y ≐
      jetAct Q F Rb T i (coeffUnit Q F Rb T) (jetZero Q F i)) :
    Γ ⊢[PRAAx] entry (jetScale q F i Q (reductionCofactor q Q F i Y)) j ≐
      coeffScale q F one (entry Y j) := by
  have hz : Γ ⊢[PRAAx] coeffMul Q F Rb T (coeffUnit Q F Rb T) (entry Y j) ≐
      coeffMul Q F Rb T (coeffUnit Q F Rb T) (coeffZero Q F) :=
    (jet_act_at Q F Rb T i _ Y j hj).eqSymm.eqTrans ((entry_congr red (.eqRefl j)).eqTrans
      ((jet_act_at Q F Rb T i _ (jetZero Q F i) j hj).eqTrans
        (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at Q F i j hj))))
  refine (jet_scale_at q F i Q _ j hj).eqTrans ?_
  refine (scalar_right_congr q F Q (reduction_cofactor_at q Q F i Y j hj)).eqTrans ?_
  exact kernel_vector q Q F Rb T (entry Y j) hq hQ hF hRb dv hz

/-- A table whose class is zero modulo a divisor `Q` of the modulus is `Q` times a table, at the
length of the reduction. -/
theorem reduction_kernel (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (Y : PTm n)
    (h : reductionMap c Q T i hQ dv hi (ofTable c Y) = 0) :
    restrict c i hi (ofTable c Y) =
      ofTable (atLength c i) (jetScale c.q c.F i Q (reductionCofactor c.q Q c.F i Y)) := by
  have hb : ofTable (reducedContext c Q T i hQ) Y =
      ofTable (reducedContext c Q T i hQ) (jetZero Q c.F i) :=
    (reductionMap_table c Q T i hQ dv hi Y).symm.trans h
  have red : Γ ⊢[PRAAx] jetAct Q c.F (residueRelation c.q Q c.F c.R) T i
      (coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) Y ≐
      jetAct Q c.F (residueRelation c.q Q c.F c.R) T i
        (coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) (jetZero Q c.F i) :=
    (of_table_eq (reducedContext c Q T i hQ)).1 hb
  have hq := table_modulus_pos c
  have hF := c.hF
  have hRb : Γ ⊢[PRAAx] lt (residueRelation c.q Q c.F c.R) (pw Q c.F) :=
    (reducedContext c Q T i hQ).hR
  refine (of_table_reduced_entries (atLength c i)
    (jetScale c.q c.F i Q (reductionCofactor c.q Q c.F i Y)) Y ?_).symm
  show Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
    entry (Syn.shift (jetScale c.q c.F i Q (reductionCofactor c.q Q c.F i Y))) (var 0) ≐
      coeffScale (Syn.shift c.q) (Syn.shift c.F) one (entry (Syn.shift Y) (var 0)))
  ipra_enter [hj] with [hq,hQ,hF,hRb,dv,red] using
    [subst_jetScale,subst_reductionCofactor,subst_jetAct,subst_coeffUnit,subst_jetZero,
     subst_residueRelation,dvd,pw]
  exact kernel_row _ _ _ _ _ _ _ _ hq hQ hF hRb dv hj red

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- The unit of the packet modulo `Q` sends `Q` times a vector modulo `q` to zero. -/
theorem scaled_vector_kernel (q Q F Rb T z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hQ : Γ ⊢[PRAAx] le two Q) (hF : Γ ⊢[PRAAx] le one F) (hRb : Γ ⊢[PRAAx] lt Rb (pw Q F))
    (dv : Γ ⊢[PRAAx] dvd Q q) :
    Γ ⊢[PRAAx] coeffMul Q F Rb T (coeffUnit Q F Rb T) (coeffScale q F Q z) ≐
      coeffMul Q F Rb T (coeffUnit Q F Rb T) (coeffZero Q F) := by
  have posQ := le_trans Common.one_le_two hQ
  have factor := eq_of_dvd' (Common.pos_of_one_le posQ) dv
  have v := scaled_vector_zero q Q F z _ hq posQ factor
  have v' : Γ ⊢[PRAAx] coeffScale Q F one (coeffScale q F Q z) ≐
      coeffScale Q F one (coeffZero Q F) := by
    simp only [coordinate_scale, coordinate_zero]
    exact v
  exact (monic_unit_action Q F Rb T _ hQ hF hRb).eqTrans
    (v'.eqTrans (monic_unit_action Q F Rb T _ hQ hF hRb).eqSymm)

omit [ModularCoefficients] [PackedMonicCoefficients] in
private theorem scaled_row (q Q F Rb T N i Z j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hQ : Γ ⊢[PRAAx] le two Q) (hF : Γ ⊢[PRAAx] le one F) (hRb : Γ ⊢[PRAAx] lt Rb (pw Q F))
    (dv : Γ ⊢[PRAAx] dvd Q q) (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry (jetAct Q F Rb T i (coeffUnit Q F Rb T) (jetScale q F N Q Z)) j ≐
      entry (jetAct Q F Rb T i (coeffUnit Q F Rb T) (jetZero Q F i)) j := by
  refine (jet_act_at Q F Rb T i _ _ j hj).eqTrans (Prf.eqTrans ?_
    (jet_act_at Q F Rb T i _ _ j hj).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _)
    (jet_scale_at q F N Q Z j (lt_of_lt_of_le hj hi))).eqTrans ?_
  exact (scaled_vector_kernel q Q F Rb T (entry Z j) hq hQ hF hRb dv).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at Q F i j hj).eqSymm)

/-- `Q` times a table reduces to zero modulo `Q`. -/
theorem reduction_scale_zero (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (Z : PTm n) :
    reductionMap c Q T i hQ dv hi (ofTable c (jetScale c.q c.F c.N Q Z)) = 0 := by
  refine (reductionMap_table c Q T i hQ dv hi _).trans ?_
  show ofTable (reducedContext c Q T i hQ) (jetScale c.q c.F c.N Q Z) =
    ofTable (reducedContext c Q T i hQ) (jetZero Q c.F i)
  apply (of_table_eq (reducedContext c Q T i hQ)).2
  have hq := table_modulus_pos c
  have hF := c.hF
  have hRb : Γ ⊢[PRAAx] lt (residueRelation c.q Q c.F c.R) (pw Q c.F) :=
    (reducedContext c Q T i hQ).hR
  show Γ ⊢[PRAAx] jetAct Q c.F (residueRelation c.q Q c.F c.R) T i
      (coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) (jetScale c.q c.F c.N Q Z) ≐
    jetAct Q c.F (residueRelation c.q Q c.F c.R) T i
      (coeffUnit Q c.F (residueRelation c.q Q c.F c.R) T) (jetZero Q c.F i)
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hQ,hF,hRb,dv,hi] using
    [subst_jetScale,subst_jetAct,subst_coeffUnit,subst_jetZero,subst_residueRelation,dvd,pw]
  exact scaled_row _ _ _ _ _ _ _ _ _ hq hQ hF hRb dv hi hj

/-- The kernel of the reduction modulo `Q` is the set of multiples of `Q`. -/
theorem reduction_kernel_iff (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (Y : PTm n) :
    reductionMap c Q T i hQ dv hi (ofTable c Y) = 0 ↔
      ∃ Z : PTm n, restrict c i hi (ofTable c Y) =
        ofTable (atLength c i) (jetScale c.q c.F i Q Z) := by
  constructor
  · intro h
    exact ⟨_, reduction_kernel c Q T i hQ dv hi Y h⟩
  · rintro ⟨Z, hZ⟩
    have e1 := reductionMap_table c Q T i hQ dv hi Y
    have e2 := reductionMap_table (atLength c i) Q T i hQ dv (le_refl i) Y
    have e3 := congrArg (reductionMap (atLength c i) Q T i hQ dv (le_refl i)) hZ
    have e4 := reduction_scale_zero (atLength c i) Q T i hQ dv (le_refl i) Z
    exact e1.trans (e2.symm.trans (e3.trans e4))

#print axioms kernel_vector
#print axioms reduction_cofactor_at
#print axioms reduction_kernel
#print axioms scaled_vector_kernel
#print axioms reduction_scale_zero
#print axioms reduction_kernel_iff

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
