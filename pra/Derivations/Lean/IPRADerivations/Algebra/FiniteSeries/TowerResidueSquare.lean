import IPRADerivations.Algebra.FiniteSeries.TowerRootResidue
import IPRADerivations.Algebra.FiniteSeries.ResidueInclusion
import IPRADerivations.Algebra.FiniteSeries.TowerSourceLift
import IPRADerivations.Algebra.FiniteSeries.SeparableCertificate
import IPRADerivations.Algebra.FiniteSeries.TowerParameterUnit
import IPRADerivations.Algebra.FiniteSeries.TowerTruncation
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Commutative Residue Square and Bundled Tower Packet Specifications

This module bridges the abstract ramified tower packet
`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − p U₀)` (`F = D·a`, `q = p^k`, `X = f₀(Y)`) and its
arbitrary-precision residue quotient `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` (`G = I·a`, `1 ≤ I ≤ D`)
with the residue field `k = 𝔽_p[ȳ]/(f₀)` (`I = 1`, relation `r₁` matching
`residueVector p a A`):

- **Section 1 (Relation Unification)**: proves `scalarPow N A 1` agrees entrywise with
  `A` (`scalarPow_one_at`) and hence `substitutionVector q a N A 1 (coeffZero q a) ≐ residueVector q a A`
  (`substitutionVector_one_eq_residueVector`, `generatorRelation_one_eq_residue`), identifying the
  `I = 1` tower relation with the field-packet relation of `ResidueInclusion` and `TowerRoot`.
- **Section 2 (General `coeffHom` Scalar & Evaluation Transport)**: proves
  `coeff_hom_scalar_basis` (`φ(c · e₀) = c · e₀`) and `packed_eval_reduce_vec`.
- **Section 3 (Bundled Tower Packet Specifications)**: provides `tower_packet_spec`,
  `tower_packet_spec_scalar`, and `tower_packet_spec_of_residue_inv` packaging
  `1 ≤ F`, `R < q^F`, `X^D = p U₀`, and `U₀ V = 1`.
- **Section 4 (Commutative Square at Arbitrary Truncation `1 ≤ I ≤ D`)**:
  proves kernel extraction modulo `p` in `𝒜̄` (`tower_truncation_kernel_p`) and uses
  `hensel_root_unique` in `𝒜̄` to identify the residue `ρ_I(W)` of the Hensel root `W`
  with the Frobenius power `y^{p^m}` when `ȳ^{p^m} = ȳ` in `k`. The two results for an arbitrary unit,
  `tower_root_residue_unit` and `tower_inclusion_residue_square_unit`, specialize to
  scalar units via `tower_packet_spec_scalar`.

All definitions and proofs live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (dvd_trans_all)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open MonicCoefficients (generator_power monic_unit_action monic_eval_basis)

section RelationUnification

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Entry `m < N` of `scalarPow N A 1` equals `entry A m`. -/
theorem scalarPow_one_at (N A m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (scalarPow N A one) m ≐ entry A m := by
  have hc : Γ ⊢[PRAAx] scalarPow N A one ≐ scalarConv N (unitSeq N) A :=
    (scalar_pow_succ N A zero).eqTrans (by ipra_rw [scalar_pow_zero N A] using [subst_scalarConv])
  have hev := (entry_congr hc (.eqRefl m)).eqTrans (scalar_conv_at N (unitSeq N) A m hm)
  let x : PTm n := pairT (pairT (unitSeq N) A) m
  have hsplit : Γ ⊢[PRAAx] ap2 (sumF natCrossBody) (succ m) x ≐
      ap2 (sumF natCrossBody) one x + ap2 (sumF (offB natCrossBody)) m (pairT one x) :=
    (congrAp2 (sumF natCrossBody) (by ipra_ring : Γ ⊢[PRAAx] succ m ≐ one + m) (.eqRefl x)).eqTrans
      (sum_split natCrossBody one m x)
  have h0N : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le m) hm
  have hfirst : Γ ⊢[PRAAx] ap2 (sumF natCrossBody) one x ≐ entry A m := by
    refine (sum_singleton natCrossBody x).eqTrans ((nat_cross_at (unitSeq N) A m zero).eqTrans ?_)
    have hu0 : Γ ⊢[PRAAx] entry (unitSeq N) zero ≐ one :=
      (unit_seq_at N zero h0N).eqTrans (monus_zero one)
    exact (congrMul hu0 (entry_congr (.eqRefl A) (monus_zero m))).eqTrans (one_mul _)
  have hrest : Γ ⊢[PRAAx] ap2 (sumF (offB natCrossBody)) m (pairT one x) ≐ zero := by
    dsimp only [x]
    refine sum_zero_of_bounded (offB natCrossBody) (pairT one (pairT (pairT (unitSeq N) A) m)) m ?_
    ipra_enter [hj] with [hm] using [subst_unitSeq, subst_entry, subst_pairT]
    ipra_scope j sh Δ shifting [N, A, m]
    have hj_le : Δ ⊢[PRAAx] le (succ j) m' := hj
    have hsucc_lt : Δ ⊢[PRAAx] lt (succ j) N' := lt_of_le_of_lt hj_le hm
    have hsj : Δ ⊢[PRAAx] one + j ≐ succ j := by ipra_ring
    have hu_zero : Δ ⊢[PRAAx] entry (unitSeq N') (one + j) ≐ zero :=
      (entry_congr (.eqRefl _) hsj).eqTrans
        ((unit_seq_at N' (succ j) hsucc_lt).eqTrans
          ((succ_monus_succ zero j).eqTrans (zero_monus j)))
    have hoff : Δ ⊢[PRAAx] inst2 (offB natCrossBody) j (pairT one (pairT (pairT (unitSeq N') A') m')) ≐
        entry (unitSeq N') (one + j) * entry A' (monus m' (one + j)) := by
      rw [inst2_offB]
      refine (congrInst2 natCrossBody (congrAdd (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)).eqTrans ?_
      exact nat_cross_at (unitSeq N') A' m' (one + j)
    exact hoff.eqTrans ((congrMul hu_zero (.eqRefl _)).eqTrans (zero_mul _))
  exact hev.eqTrans (hsplit.eqTrans ((congrAdd hfirst hrest).eqTrans (add_zero _)))

theorem coeffScale_one_scalarPow_one [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
    (q a N A : PTm n) (hq : Γ ⊢[PRAAx] le one q) (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] coeffScale q a one (scalarPow N A one) ≐ coeffScale q a one A := by
  let _ := hq
  simp only [CoordinateCoefficients.coordinate_scale]
  refine packed_vectors_eq_of_entries a _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [haN] using [subst_scalarVector, subst_scalarPow]
  ipra_scope j sh Δ shifting [q, a, N, A]
  exact (scalar_vector_at q' a' one (scalarPow N' A' one) j hj).eqTrans
    ((congrAp2 remF (congrMul (.eqRefl one) (scalarPow_one_at N' A' j (lt_of_lt_of_le hj haN))) (.eqRefl q')).eqTrans
      (scalar_vector_at q' a' one A' j hj).eqSymm)

/-- The substitution relation vector with `D = 1, Z = 0` coincides with `residueVector q a A`. -/
theorem substitutionVector_one_eq_residueVector
    [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (q a N A : PTm n) (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le two a)
    (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] substitutionVector q a N A one (coeffZero q a) ≐ residueVector q a A := by
  have pos := le_trans Common.one_le_two hq
  unfold substitutionVector residueVector
  have hlp := (low_power_vector q a N A one hq ha haN).eqTrans
    (coeffScale_one_scalarPow_one q a N A pos haN)
  have hsc : Γ ⊢[PRAAx] coeffScale q a (pred q) (lowPower q a N A one) ≐
      scalarVector q a (pred q) A := by
    refine (scalar_right_congr q a (pred q) hlp).eqTrans ?_
    refine (scale_mul q a (pred q) one A pos).eqTrans ?_
    rw [← CoordinateCoefficients.coordinate_scale]
    exact scale_scalar_congr q a A (by ipra_ring : Γ ⊢[PRAAx] pred q * one ≐ pred q)
  refine (sum_congr q a (.eqRefl _) hsc).eqTrans ?_
  rw [← CoordinateCoefficients.coordinate_scale]
  exact zero_scalar q a (pred q) A pos

/-- The relation parameter of the `I = 1` tower packet equals that of the residue field packet. -/
theorem generatorRelation_one_eq_residue
    [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (q a N A : PTm n) (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le two a)
    (haN : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] generatorRelation q a (substitutionVector q a N A one (coeffZero q a)) ≐
      generatorRelation q a (residueVector q a A) := by
  ipra_rw [substitutionVector_one_eq_residueVector q a N A hq ha haN] using [subst_generatorRelation]

end RelationUnification

section HomTransport

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Any coefficient homomorphism commutes with scalar multiples of the multiplicative identity `e₀`. -/
theorem coeff_hom_scalar_basis (φ : PTm 2) (q F R S p G r T x c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S p G r T x) :
    Γ ⊢[PRAAx] inst2 φ (coeffScale q F c (basis q F zero)) x ≐
      coeffScale p G c (basis p G zero) := by
  let : UnitalCoefficients := ⟨monic_unit_action⟩
  have h1 : Γ ⊢[PRAAx] coeffScale q F c (basis q F zero) ≐ coeffScale q F c (coeffUnit q F R S) :=
    scalar_right_congr q F c (MonicCoefficients.unit_basis q F R S hq hF hR).eqSymm
  have h2 := coeff_map_scale_of_hom φ q F R S p G r T x c (coeffUnit q F R S) hq hF hR hp hG hr hom
  have h3 := scalar_right_congr p G c (hom.andE₂.andE₁.eqTrans (MonicCoefficients.unit_basis p G r T hp hG hr))
  exact (congrInst2 φ h1 (.eqRefl x)).eqTrans (h2.eqTrans h3)

/-- `packedEvalBody` ignores extra scalar reduction modulo `p` on length-`a` inputs. -/
theorem packed_eval_reduce_vec (p G r T w a V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (coeffScale p a one V) (packedEvalData p G r T w a) ≐
      packedEval p G r T w a V :=
  (monic_eval_at p G r T w a _).eqTrans (by
    rw [CoordinateCoefficients.coordinate_scale]
    exact (packed_eval_scalar_vector p G r T w a one V hp).eqTrans (monic_eval_reduced p G r T w a V hp))

end HomTransport

section BundledPacket

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem le_succ_of_mul_top {D a F N : PTm n}
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) :
    Γ ⊢[PRAAx] le (succ a) N := by
  refine .orE (zero_or_succ D) ?_ ?_
  · have hD0 : ((D ≐ zero) :: Γ) ⊢[PRAAx] D ≐ zero := Prf.hyp0
    have hF0 : ((D ≐ zero) :: Γ) ⊢[PRAAx] F ≐ zero :=
      hFD.wk.eqSymm.eqTrans ((congrMul hD0 (.eqRefl a)).eqTrans (zero_mul a))
    have hlt0 : ((D ≐ zero) :: Γ) ⊢[PRAAx] lt zero zero :=
      lt_congr (.eqRefl zero) hF0 (lt_of_lt_of_le (zero_lt_succ one) hF.wk)
    exact lt_zero_absurd _ hlt0
  · have hD1 : ((D ≐ succ (pred D)) :: Γ) ⊢[PRAAx] le one D :=
      le_congr (.eqRefl one) (Prf.hyp0 : ((D ≐ succ (pred D)) :: Γ) ⊢[PRAAx] D ≐ succ (pred D)).eqSymm
        (Common.succ_le_succ (zero_le (pred D)))
    have haF : ((D ≐ succ (pred D)) :: Γ) ⊢[PRAAx] le a F :=
      le_congr (one_mul a) hFD.wk (Common.mul_le_mul hD1 (le_refl a))
    exact le_of_lt (lt_of_le_of_lt (Common.succ_le_succ haF) size.wk)

/-- Bundled packet verification for `X = f₀(Y)` satisfying `X^D = p U₀` and `U₀ V = 1`. -/
theorem tower_packet_spec (p k F N A D a S U0 V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) := by
  intro q R X
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have self : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have hpow := tower_parameter_power p k F N A D a S U0 hq hF hFD size (le_succ_of_mul_top hF hFD size)
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
  exact .andI hF1 (.andI hR (.andI hpow inv))

/-- Specialization of `tower_packet_spec` to a scalar unit `U₀ = u·e₀` with `u·v ≡ 1 (mod q)`. -/
theorem tower_packet_spec_scalar (p k F N A D a S u v : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let V := coeffScale q F v (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) := by
  intro q U0 V R X
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  exact tower_packet_spec p k F N A D a S U0 V hp hk hF hFD size haN hA1 high
    (monic_scalar_unit_inverse q F R S u v hq hF1 hR huv)

/-- Specialization of `tower_packet_spec` to a general unit `U₀` whose residue modulo `p` is inverted by `w₀`. -/
theorem tower_packet_spec_of_residue_inv [PackedMonicCoefficients]
    (p k F N A D E a S T U0 S₂ w0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (ha : Γ ⊢[PRAAx] le two a)
    (hIE : Γ ⊢[PRAAx] one + E ≐ D) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0)
    let tY := packedEval q F R S Y (E * a) (scalarQuotient q S₂ N A a d (E * a))
    let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E * a))
    let m := coeffMul q F R S tY (packedEval q F R S Y (succ a) A)
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
    let V := coeffMul q F R S (coeffMul q F R S w0 G) (geometric q F R S (coeffScale q F p h₂) k)
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏
      (coeffPower q F R S X D ≐ coeffScale q F p U0) ⋏
      (coeffMul q F R S U0 V ≐ coeffUnit q F R S) := by
  intro q R Y X d tY H m G h₂ V
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  exact tower_packet_spec p k F N A D a S U0 V hp hk hF hFD size haN hA1 high
    (tower_parameter_unit p k F N A D E a S T U0 S₂ w0 hp hk hF hFD size ha hIE haN lead high resid)

end BundledPacket

section CommutativeSquare

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem lt_succ_of_le_mul {D G F I E a N : PTm n}
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) :
    (Γ ⊢[PRAAx] lt (succ G) N) ∧ (Γ ⊢[PRAAx] lt (succ a) N) := by
  have hGF : Γ ⊢[PRAAx] le G F :=
    le_congr hGI
      ((by ipra_ring : Γ ⊢[PRAAx] I * a + E * a ≐ (I + E) * a).eqTrans
        ((congrMul hIE (.eqRefl a)).eqTrans hFD))
      (le_add_right (I * a) (E * a))
  have hIa : Γ ⊢[PRAAx] le a G :=
    le_congr (one_mul a) hGI (Common.mul_le_mul hI (le_refl a))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) N := lt_of_le_of_lt (Common.succ_le_succ hGF) size
  have sizeA : Γ ⊢[PRAAx] lt (succ a) N := lt_of_le_of_lt (Common.succ_le_succ hIa) sizeG
  exact ⟨sizeG, sizeA⟩

omit [PackedMonicCoefficients] in
/-- Kernel of the truncation map `(ℤ/p)[y]/(f₀(y)^I) → (ℤ/p)[ȳ]/(f₀(ȳ))`:
any element `c` mapping to zero in the residue field is divisible by `f₀(y)`. -/
theorem tower_truncation_kernel_p (p G N A I a T T₀ S₂ c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hc :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] packedEval p a r1 T₀ (basis p a one) G c ≐ coeffZero p a) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let y := basis p G one
    let xI := packedEval p G rI T y (succ a) A
    Γ ⊢[PRAAx] coeffScale p G one c ≐
      coeffMul p G rI T xI (packedEval p G rI T y (pred I * a) (scalarQuotient p S₂ N A a c (pred I * a))) := by
  intro rI y xI
  let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let y1 := basis p a one
  let xk := packedEvalData p a r1 T₀ y1 G
  have posp := le_trans Common.one_le_two hp
  have hG1 := le_trans Common.one_le_two hG
  have ha1 := le_trans Common.one_le_two ha
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have hr1 : Γ ⊢[PRAAx] lt r1 (pw p a) := generator_relation_lt p a _ posp
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot p zero zero) (pw p two) := weighted_root_lt p zero two zero posp h12
  have hIp : Γ ⊢[PRAAx] I ≐ succ (pred I) := Common.pos_of_one_le hI
  have hIE : Γ ⊢[PRAAx] one + pred I ≐ I :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred I ≐ succ (pred I)).eqTrans hIp.eqSymm
  have haG : Γ ⊢[PRAAx] a + pred I * a ≐ G :=
    (by ipra_ring : Γ ⊢[PRAAx] a + pred I * a ≐ (one + pred I) * a).eqTrans ((congrMul hIE (.eqRefl a)).eqTrans hGI)
  have hAp := scalar_image_vanish p p G N A a posp posp selfp highp
  have topp := scalar_image_top p p G rI T N A a hp posp selfp hG1 hrI haN leadp
  have hAp1 := scalar_image_vanish p p a N A a posp posp selfp highp
  have topp1 := scalar_image_top p p a r1 T₀ N A a hp posp selfp ha1 hr1 haN leadp
  have hom := tower_truncation_hom p G a N A I one (pred I) a T T₀ hp hG hGI sizeG ha (one_mul a) hIE hAp1 topp1
  have gen : Γ ⊢[PRAAx] inst2 packedEvalBody y xk ≐ y1 :=
    (monic_eval_at p a r1 T₀ y1 G y).eqTrans
      ((monic_eval_basis p a r1 T₀ y1 G one hp ha1 hr1
          (lt_of_lt_of_le (Order.lt_succ_of_le (le_refl one)) hG)).eqTrans
        (generator_power p a r1 T₀ one hp ha hr1 ha))
  have ha_le_G : Γ ⊢[PRAAx] le a G :=
    le_congr (one_mul a) hGI (Common.mul_le_mul hI (le_refl a))
  have sizeA : Γ ⊢[PRAAx] lt (succ a) N := lt_of_le_of_lt (Common.succ_le_succ ha_le_G) sizeG
  have sub1 := monic_substitution p a N A one a T₀ (coeffZero p a) hp ha (one_mul a) sizeA hAp1 topp1
    (Coefficients.scalar_zero_vec p a one)
  have pow1 : Γ ⊢[PRAAx] coeffPower p a r1 T₀ (packedEval p a r1 T₀ y1 (succ a) A) one ≐
      packedEval p a r1 T₀ y1 (succ a) A := by
    let : UnitalCoefficients := ⟨monic_unit_action⟩
    exact (coeff_power_succ p a r1 T₀ _ zero).eqTrans
      ((mul_pair_congr p a r1 T₀ (coeff_power_zero p a r1 T₀ _) (.eqRefl _)).eqTrans
        ((monic_unit_action p a r1 T₀ _ hp ha1 hr1).eqTrans
          (monic_eval_reduced p a r1 T₀ y1 (succ a) A posp)))
  have te := tower_eval_scalar p a r1 T₀ y1 N A a hp ha1 hr1 hAp1 (le_of_lt sizeA)
  have nil : Γ ⊢[PRAAx] packedEval p a r1 T₀ y1 (succ a) A ≐ coeffZero p a :=
    (pow1.eqSymm.eqTrans (coeff_power_congr p a r1 T₀ te.eqSymm (.eqRefl one))).eqTrans sub1
  have hg := scalar_image_monic p p two (weightedRoot p zero zero) S₂ N A a hp posp selfp h12 hR₂ haN leadp highp
  have hz : Γ ⊢[PRAAx] inst2 packedEvalBody c xk ≐ coeffZero p a :=
    (monic_eval_at p a r1 T₀ y1 G c).eqTrans hc
  have kern := residue_kernel packedEvalBody p p G rI T a r1 T₀ xk S₂ N A (pred I * a) c
    hp hp selfp hG hrI ha hr1 haG (le_of_lt sizeG) hg hom gen nil hz
  have kill_p : Γ ⊢[PRAAx] coeffScale p G p
      (packedEval p G rI T y a (residueCofactor p p S₂ N A a c (pred I * a))) ≐ coeffZero p G :=
    ModularCoefficients.coeff_scale_dvd p G p _ posp selfp
  refine kern.eqTrans ((sum_congr p G (.eqRefl _) kill_p).eqTrans ?_)
  refine (add_comm_vec p G _ _).eqTrans ((zero_add_product p G rI T _ xI posp).eqTrans ?_)
  exact coeff_mul_comm p G rI T _ xI posp hG1

/-- In `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` (`1 ≤ I ≤ D`), when `ȳ^{p^m} = ȳ` in `k`, the residue
`ρ_I(W)` of the Hensel root `W` equals `y^{p^m}`. -/
theorem tower_root_residue_unit (p k F G N A D I E a S T T₀ U0 V S₂ s m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W xI ≐
      coeffPower p G rI T (basis p G one) (pw p m) := by
  intro q R u0 W rI xI
  let : UnitalCoefficients := ⟨monic_unit_action⟩
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have ha1 := le_trans Common.one_le_two ha
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have selfq : Γ ⊢[PRAAx] dvd q q := dvd_self' (Common.pos_of_one_le posq)
  have selfp : Γ ⊢[PRAAx] dvd p p := dvd_self' (Common.pos_of_one_le posp)
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have leadp : Γ ⊢[PRAAx] rem (entry A a) p ≐ one :=
    (congrAp2 remF hA1 (.eqRefl p)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posp) h2p).andE₂
  have highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
    ipra_enter [hi, hai] with [hd] using [subst_entry]
    exact dvd_trans_all hd ((high.allOpen.wk2.impE hi).impE hai)
  have ⟨sizeG, sizeA⟩ := lt_succ_of_le_mul hI hIE hGI hFD size
  have hIp : Γ ⊢[PRAAx] I ≐ succ (pred I) := Common.pos_of_one_le hI
  have hI_1E : Γ ⊢[PRAAx] one + pred I ≐ I :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred I ≐ succ (pred I)).eqTrans hIp.eqSymm
  have hD_pos : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have hD_1E : Γ ⊢[PRAAx] one + pred D ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + pred D ≐ succ (pred D)).eqTrans (Common.pos_of_one_le hD_pos).eqSymm
  have hpred_qp : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  have hpred_pp : Γ ⊢[PRAAx] rem (pred p) p ≐ pred p :=
    (Division.div_mod_of_lt (Common.pos_of_one_le posp) (Common.pred_lt (Common.pos_of_one_le posp))).andE₂
  -- Local ring objects in `𝒜'`, `𝒜̄`, and `k`
  let Y := basis q F one
  let X := packedEval q F R S Y (succ a) A
  let c₀ := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0)
  let b0 := towerCofactor p q F R S S₂ N A a one (pred D) a V c₀
  let C := newtonWitC q F R S (succ a) A X Y u0 (coeffUnit q F R S) b0 (D * k)
  let φ := composeBody projectBody packedEvalBody
  let y := basis p G one
  let z := packedEval p G rI T y (succ a) A
  let vR := inst2 φ W xI
  let wF := coeffPower p G rI T y (pw p m)
  let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  -- Residue homomorphism `𝒜' → 𝒜̄` and basic nilpotence / root facts
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    h2p hq hd hF hFD size hG hGI hIE haN leadq high
  have hom : Γ ⊢[PRAAx] coeffHom φ q F R S p G rI T xI := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 φ Y xI ≐ y := data.andE₂.andE₁
  have hAq := scalar_image_vanish q q F N A a posq posq selfq high
  have topq := scalar_image_top q q F R S N A a hq posq selfq hF1 hR haN leadq
  have hsep : Γ ⊢[PRAAx] c₀ ≐ coeffMul q F R S X b0 :=
    tower_separable p q F N A D (pred D) a S T₀ U0 V S₂ s
      h2p hq hd hpred_qp hF hFD size ha hD_1E haN leadq high inv sepk
  have hroot := tower_root p k F N A D a S U0 u0 b0 hq hF hFD size (le_of_lt sizeA) hAq topq
    (monic_eval_reduced q F R S Y a s posq) hsep
  have hy_red : Γ ⊢[PRAAx] coeffScale p G one y ≐ y := generator_reduced p G rI T h2p hG hrI
  have hz_red : Γ ⊢[PRAAx] coeffScale p G one z ≐ z := monic_eval_reduced p G rI T y (succ a) A posp
  have hzK : Γ ⊢[PRAAx] coeffPower p G rI T z I ≐ coeffZero p G := data.andE₂.andE₂
  have hv_red : Γ ⊢[PRAAx] coeffScale p G one vR ≐ vR :=
    (coeff_map_scale_of_hom φ q F R S p G rI T xI one W hq hF1 hR h2p hG1 hrI hom).eqSymm.eqTrans
      (congrInst2 φ hroot.andE₂.andE₁ (.eqRefl xI))
  have hpm1 : Γ ⊢[PRAAx] le one (pw p m) := le_trans hI hm
  have hw_red : Γ ⊢[PRAAx] coeffScale p G one wF ≐ wF := one_scaled_power p G rI T y (pw p m) posp hpm1
  have hfv : Γ ⊢[PRAAx] packedEval p G rI T vR (succ a) A ≐ coeffZero p G :=
    (coeff_map_packed_eval φ q F R S p G rI T xI W (succ a) A posq posp hom).eqSymm.eqTrans
      ((congrInst2 φ hroot.andE₂.andE₂.andE₁ (.eqRefl xI)).eqTrans hom.andE₁)
  have hAp := scalar_image_vanish p p G N A a posp posp selfp highp
  have topp := scalar_image_top p p G rI T N A a h2p posp selfp hG1 hrI haN leadp
  have hfw : Γ ⊢[PRAAx] packedEval p G rI T wF (succ a) A ≐ coeffZero p G :=
    (tower_eval_scalar p G rI T wF N A a h2p hG1 hrI hAp (le_of_lt sizeA)).eqSymm.eqTrans
      (frobenius_root p G N A I a T m hp hG hGI sizeG hAp topp hm)
  have hz_img : Γ ⊢[PRAAx] inst2 φ X xI ≐ z :=
    (coeff_map_packed_eval φ q F R S p G rI T xI Y (succ a) A posq posp hom).eqTrans
      (packed_eval_point_congr p G rI T (succ a) A gen)
  have hv0 : Γ ⊢[PRAAx] vR ≐ coeffAdd p G y (coeffMul p G rI T z (inst2 φ C xI)) := by
    refine (congrInst2 φ hroot.andE₂.andE₂.andE₂.andE₂ (.eqRefl xI)).eqTrans ?_
    refine (coeff_map_add φ q F R S p G rI T xI Y (coeffMul q F R S X C) hom).eqTrans ?_
    exact sum_congr p G gen
      ((coeff_map_mul φ q F R S p G rI T xI X C hom).eqTrans (mul_pair_congr p G rI T hz_img (.eqRefl _)))
  -- Show `wF = y + z * c₂` via `tower_truncation_kernel_p` over `𝒜̄ → k`
  have hAp1 := scalar_image_vanish p p a N A a posp posp selfp highp
  have hr1_lt : Γ ⊢[PRAAx] lt r1 (pw p a) := generator_relation_lt p a _ posp
  have topp1 := scalar_image_top p p a r1 T₀ N A a h2p posp selfp ha1 hr1_lt haN leadp
  have hom_t := tower_truncation_hom p G a N A I one (pred I) a T T₀ h2p hG hGI sizeG ha (one_mul a) hI_1E hAp1 topp1
  let xk := packedEvalData p a r1 T₀ (basis p a one) G
  have gen_t : Γ ⊢[PRAAx] inst2 packedEvalBody y xk ≐ basis p a one :=
    (monic_eval_at p a r1 T₀ (basis p a one) G y).eqTrans
      ((monic_eval_basis p a r1 T₀ (basis p a one) G one h2p ha1 hr1_lt
          (lt_of_lt_of_le (Order.lt_succ_of_le (le_refl one)) hG)).eqTrans
        (generator_power p a r1 T₀ one h2p ha hr1_lt ha))
  have same_wy : Γ ⊢[PRAAx] inst2 packedEvalBody wF xk ≐ inst2 packedEvalBody y xk := by
    refine (coeff_map_power packedEvalBody p G rI T p a r1 T₀ xk y (pw p m) hom_t).eqTrans ?_
    exact ((coeff_power_congr p a r1 T₀ gen_t (.eqRefl (pw p m))).eqTrans hFrob).eqTrans gen_t.eqSymm
  have hz_diff : Γ ⊢[PRAAx] packedEval p a r1 T₀ (basis p a one) G (coeffSub p G wF y) ≐ coeffZero p a :=
    (monic_eval_at p a r1 T₀ (basis p a one) G _).eqSymm.eqTrans
      (coeff_map_difference packedEvalBody p p G rI T a r1 T₀ xk wF y h2p h2p hpred_pp hG1 hrI ha1 hr1_lt hom_t same_wy)
  let c₂ := packedEval p G rI T y (pred I * a) (scalarQuotient p S₂ N A a (coeffSub p G wF y) (pred I * a))
  have hkern := tower_truncation_kernel_p p G N A I a T T₀ S₂ (coeffSub p G wF y)
    h2p hG hGI hI sizeG ha haN leadp highp hz_diff
  have hdiff_sub : Γ ⊢[PRAAx] coeffSub p G wF y ≐ coeffMul p G rI T z c₂ :=
    (coeff_add_reduced_any p G wF (coeffScale p G (pred p) y) posp).eqSymm.eqTrans hkern
  have hw0 : Γ ⊢[PRAAx] wF ≐ coeffAdd p G y (coeffMul p G rI T z c₂) :=
    (coeff_add_of_sub p G (coeffMul p G rI T z c₂) y wF posp hy_red hw_red hdiff_sub.eqSymm).eqSymm.eqTrans
      (add_comm_vec p G _ y)
  -- Map `1 - f₀'(Y) u0 = X · b0` through `φ`
  have hinv_res : Γ ⊢[PRAAx] coeffSub p G (coeffUnit p G rI T)
      (coeffMul p G rI T (packedDeriv p G rI T y (succ a) A) (inst2 φ u0 xI)) ≐
      coeffMul p G rI T z (inst2 φ b0 xI) := by
    have hderiv_img : Γ ⊢[PRAAx] inst2 φ (packedDeriv q F R S Y (succ a) A) xI ≐
        packedDeriv p G rI T y (succ a) A :=
      (coeff_map_packed_deriv φ q F R S p G rI T xI Y (succ a) A posq posp hom).eqTrans
        (packed_deriv_congr p G rI T gen (.eqRefl _) (.eqRefl _))
    have hc₀_img : Γ ⊢[PRAAx] inst2 φ c₀ xI ≐ coeffSub p G (coeffUnit p G rI T)
        (coeffMul p G rI T (packedDeriv p G rI T y (succ a) A) (inst2 φ u0 xI)) := by
      refine (coeff_map_add φ q F R S p G rI T xI _ _ hom).eqTrans ?_
      refine sum_congr p G hom.andE₂.andE₁ ?_
      refine (coeff_map_scale_of_hom φ q F R S p G rI T xI (pred q) _ hq hF1 hR h2p hG1 hrI hom).eqTrans ?_
      refine ((coeff_scale_rem p G (pred q) _ posp).eqTrans (scale_scalar_congr p G _ hpred_qp)).eqTrans ?_
      refine scalar_right_congr p G (pred p) ?_
      exact (coeff_map_mul φ q F R S p G rI T xI _ u0 hom).eqTrans
        (mul_pair_congr p G rI T hderiv_img (.eqRefl _))
    have hrhs_img : Γ ⊢[PRAAx] inst2 φ (coeffMul q F R S X b0) xI ≐ coeffMul p G rI T z (inst2 φ b0 xI) :=
      (coeff_map_mul φ q F R S p G rI T xI X b0 hom).eqTrans (mul_pair_congr p G rI T hz_img (.eqRefl _))
    exact hc₀_img.eqSymm.eqTrans ((congrInst2 φ hsep (.eqRefl xI)).eqTrans hrhs_img)
  exact hensel_root_unique p G rI T (succ a) A z I y (inst2 φ u0 xI) (inst2 φ b0 xI)
    (inst2 φ C xI) c₂ vR wF h2p hG1 hrI hz_red hzK hy_red hv_red hw_red hfv hfw hv0 hw0 hinv_res

/-- Commutative residue square at arbitrary truncation `1 ≤ I ≤ D`:
embedding `e ∈ E` via `W` then reducing modulo `(p, X^I)` equals evaluating `e`
at `y^{p^m}` inside `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` whenever `ȳ^{p^m} = ȳ` in `k`. -/
theorem tower_inclusion_residue_square_unit (p k F G N A D I E a S T T₀ U0 V S₂ s m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r1 T₀ (packedDeriv p a r1 T₀ (basis p a one) (succ a) A)
          (packedEval p a r1 T₀ (basis p a one) a s) ≐ coeffUnit p a r1 T₀)
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (packedEval q F R S W a e) xI ≐
      packedEval p G rI T wI a e := by
  intro q R u0 W rI xI wI
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    h2p hq hd hF hFD size hG hGI hIE haN leadq high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G rI T xI := data.andE₁
  have rW := tower_root_residue_unit p k F G N A D I E a S T T₀ U0 V S₂ s m
    hp hk hF hFD size hG hGI hI hIE ha haN hA1 high inv sepk hm hFrob
  exact (coeff_map_packed_eval _ q F R S p G rI T xI W a e posq posp hom).eqTrans
    (packed_eval_point_congr p G rI T a e rW)

/-- Scalar case of `tower_root_residue_unit` with `u·v ≡ 1 (mod p^k)`. -/
theorem tower_root_residue_I (p k F G N A D I E a S T T₀ u v S₂ s m : PTm n)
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
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W xI ≐
      coeffPower p G rI T (basis p G one) (pw p m) := by
  have packet := tower_packet_spec_scalar p k F N A D a S u v hp.andE₁ hk hF hFD size haN hA1 high huv
  exact tower_root_residue_unit p k F G N A D I E a S T T₀
    (coeffScale (pw p k) F u (basis (pw p k) F zero)) (coeffScale (pw p k) F v (basis (pw p k) F zero))
    S₂ s m hp hk hF hFD size hG hGI hI hIE ha haN hA1 high packet.andE₂.andE₂.andE₂ sepk hm hFrob

/-- Scalar case of `tower_inclusion_residue_square_unit` with `u·v ≡ 1 (mod p^k)`. -/
theorem tower_inclusion_residue_square (p k F G N A D I E a S T T₀ u v S₂ s m e : PTm n)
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
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (packedEval q F R S W a e) xI ≐
      packedEval p G rI T wI a e := by
  have packet := tower_packet_spec_scalar p k F N A D a S u v hp.andE₁ hk hF hFD size haN hA1 high huv
  exact tower_inclusion_residue_square_unit p k F G N A D I E a S T T₀
    (coeffScale (pw p k) F u (basis (pw p k) F zero)) (coeffScale (pw p k) F v (basis (pw p k) F zero))
    S₂ s m e hp hk hF hFD size hG hGI hI hIE ha haN hA1 high packet.andE₂.andE₂.andE₂ sepk hm hFrob

/-- Certificate version of `tower_inclusion_residue_square`: replaces separability in `k`
by a Bézout certificate on number sequences modulo `p`. -/
theorem tower_inclusion_residue_square_certificate (p k F G N A D I E a S T T₀ u v S₂ s t m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (cert : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (a + a)) ⟶
      rem (entry (Syn.shift (scalarPolyMul a a (derivativeSequence a A) s)) (var 0)) (Syn.shift p) ≐
        rem (entry (Syn.shift (scalarPolyMul (succ a) (pred a) A t)) (var 0) + eqb (var 0) zero)
          (Syn.shift p)))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hFrob :
      let r1 := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffPower p a r1 T₀ (basis p a one) (pw p m) ≐ basis p a one) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p m)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (packedEval q F R S W a e) xI ≐
      packedEval p G rI T wI a e := by
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two (pw p k) :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have leadq : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one :=
    (congrAp2 remF hA1 (.eqRefl (pw p k))).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have ⟨_sizeG, sizeA⟩ := lt_succ_of_le_mul hI hIE hGI hFD size
  exact tower_inclusion_residue_square p k F G N A D I E a S T T₀ u v S₂ s m e
    hp hk hF hFD size hG hGI hI hIE ha haN hA1 high huv
    (separable_of_certificate p (pw p k) a N A T₀ s t h2p posq hd ha sizeA leadq high cert)
    hm hFrob

#print axioms scalarPow_one_at
#print axioms coeffScale_one_scalarPow_one
#print axioms substitutionVector_one_eq_residueVector
#print axioms generatorRelation_one_eq_residue
#print axioms coeff_hom_scalar_basis
#print axioms packed_eval_reduce_vec
#print axioms tower_packet_spec
#print axioms tower_packet_spec_scalar
#print axioms tower_packet_spec_of_residue_inv
#print axioms tower_truncation_kernel_p
#print axioms tower_root_residue_unit
#print axioms tower_inclusion_residue_square_unit
#print axioms tower_root_residue_I
#print axioms tower_inclusion_residue_square
#print axioms tower_inclusion_residue_square_certificate

end CommutativeSquare

end LeanProofs.IPRA.Algebra.FiniteSeries
