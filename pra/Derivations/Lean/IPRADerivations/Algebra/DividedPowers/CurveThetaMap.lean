import IPRADerivations.Algebra.DividedPowers.CurveMap

/-! # Transport the logarithmic derivative and theta factor

The equation V′ = b + X fixes all of V once X and b are mapped.
The equation T′ = −TV then determines T inductively. The map
preserves the minus sign because both algebras use the same modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readerMappedThrough (f g : PTm 2) (x A B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    inst2 f (inst2 g (var 0) (Syn.shift A)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift B))
ipra_subst readerMappedThrough [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem reader_mapped_at {f g : PTm 2} {x A B m i : PTm n}
    (rows : Γ ⊢[PRAAx] readerMappedThrough f g x A B m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 f (inst2 g i A) x ≐ inst2 g i B := by
  ipra_elim rows at i with [Common.lt_succ_of_le hi] using [readerMappedThrough,subst_inst2]

theorem jet_map_reader {f g : PTm 2} {x A B m : PTm n}
    (rows : Γ ⊢[PRAAx] readerMappedThrough f g x A B m) :
    Γ ⊢[PRAAx] jetMap f (succ m) x (sequence g (succ m) A) ≐ sequence g (succ m) B := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [rows] using [subst_readerMappedThrough,subst_sequence]
  exact (jet_map_body f _ _ _).eqTrans ((congrInst2 f (sequence_decode g hi) (.eqRefl _)).eqTrans
    (reader_mapped_at rows (Common.le_of_lt_succ hi)))

private theorem extend_reader {f g : PTm 2} {x A B i : PTm n}
    (rows : Γ ⊢[PRAAx] readerMappedThrough f g x A B i)
    (last : Γ ⊢[PRAAx] inst2 f (inst2 g (succ i) A) x ≐ inst2 g (succ i) B) :
    Γ ⊢[PRAAx] readerMappedThrough f g x A B (succ i) := by
  unfold readerMappedThrough
  ipra_enter [hj] with [rows,last] using [subst_readerMappedThrough,subst_inst2]
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [early,eq] with [rows,last]
  · exact reader_mapped_at rows (Common.le_of_lt_succ early)
  · ipra_rw [eq] using [subst_inst2]
    exact last

variable [Coefficients]

theorem curve_map_v_rows {f : PTm 2} {q D R S J r s x a b c N A B : PTm n}
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) (bc : Γ ⊢[PRAAx] inst2 f b x ≐ c)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations q J r s (inst2 f a x) c N B)
    (xy : Γ ⊢[PRAAx] curveMappedThrough f x A B N) :
    Γ ⊢[PRAAx] readerMappedThrough f readV x A B N := by
  unfold readerMappedThrough
  ipra_enter [hi] with [hom,bc,ha,hb,xy] using
    [subst_coeffHom,subst_inst2,subst_curveEquations,subst_curveMappedThrough]
  ipra_cases (zero_or_succ (var 0)) as [z,k] with [hi,hom,bc,ha,hb,xy]
  · ipra_rw [z] using [subst_inst2]
    exact (congrInst2 f (readV_row ha.andE₁) (.eqRefl _)).eqTrans
      (hom.andE₁.eqTrans (readV_row hb.andE₁).eqSymm)
  · have live := le_congr k (.eqRefl _) (Common.le_of_lt_succ hi)
    ipra_rw [k] using [subst_inst2]
    refine (congrInst2 f (readV_row (curve_equations_at ha live)) (.eqRefl _)).eqTrans ?_
    refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    refine (sum_congr _ _ ?_ (curve_mapped_at xy (le_of_lt live)).andE₁).eqTrans
      (readV_row (curve_equations_at hb live)).eqSymm
    ipra_cases (zero_or_succ (pred (var 0))) as [first,tail] with [bc,hom]
    · ipra_rw [first,constant_zero,constant_zero] using [subst_inst2]
      exact bc
    · ipra_rw [tail,constant_succ,constant_succ] using [subst_inst2]
      exact hom.andE₁

variable [ModularCoefficients]

private theorem map_t_step {f : PTm 2} {q D R S J r s x a b c N A B i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations q J r s (inst2 f a x) c N B)
    (v : Γ ⊢[PRAAx] readerMappedThrough f readV x A B N)
    (t : Γ ⊢[PRAAx] readerMappedThrough f readT x A B i) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 f (inst2 readT (succ i) A) x ≐ inst2 readT (succ i) B := by
  have prod := coeff_map_binomial_of_hom f readT readV readT readV
    q D R S q J r s x A A B B i hq hq hom
    (by
      ipra_enter [hj] with [t] using [subst_readerMappedThrough]
      exact reader_mapped_at t hj)
    (by
      ipra_enter [hj] with [v,hi] using [subst_readerMappedThrough]
      exact reader_mapped_at v (le_trans hj (le_of_lt hi)))
  refine (congrInst2 f (readT_row (curve_equations_at ha hi)) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (readT_row (curve_equations_at hb hi)).eqSymm
  exact coeff_map_scale_to f _ _ _ _ _ _ _ _ _ _ _ hq hom
    (binomial_scale_one _ _ _ _ _ _ _ _ _ hq) (binomial_scale_one _ _ _ _ _ _ _ _ _ hq) prod

theorem curve_map_t_rows {f : PTm 2} {q D R S J r s x a b c N A B : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations q J r s (inst2 f a x) c N B)
    (v : Γ ⊢[PRAAx] readerMappedThrough f readV x A B N) :
    Γ ⊢[PRAAx] readerMappedThrough f readT x A B N := by
  ipra_binduct_upto N using [subst_readerMappedThrough]
  · unfold readerMappedThrough
    ipra_enter [hi] with [ha,hb,hom] using [subst_curveEquations,subst_coeffHom,subst_inst2]
    ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le _)] using [subst_inst2]
    exact (congrInst2 f (readT_row ha.andE₁) (.eqRefl _)).eqTrans
      (hom.andE₂.andE₁.eqTrans (readT_row hb.andE₁).eqSymm)
  · ipra_step [ih,hi] with [hq,hom,ha,hb,v] using
      [subst_readerMappedThrough,subst_coeffHom,subst_curveEquations,subst_inst2]
    exact extend_reader ih (map_t_step hq hom ha hb v ih hi)

#print axioms reader_mapped_at
#print axioms jet_map_reader
#print axioms curve_map_v_rows
#print axioms curve_map_t_rows

end LeanProofs.IPRA.Algebra.DividedPowers
