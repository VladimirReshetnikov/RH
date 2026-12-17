import IPRADerivations.Algebra.FiniteSeries.TowerTruncation
import IPRADerivations.Algebra.FiniteSeries.CoefficientMapComposition
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Algebra.FiniteAlgebra.ResidueZeroFold
import IPRADerivations.Foundations.CrtCoprime

/-! # The residue map of the tower packet

Let `p ∣ q` with `q − 1 ≡ p − 1` modulo `p` (for instance `q = p^k`), let
`f₀` be monic of degree `a` with scalar coefficients `A`, and `F = D·a`.

`packed_eval_entries`: the evaluation of a vector at an element of a packet
of modulus `p` depends only on the entries of the vector modulo `p`.

`relation_entry`, `relation_eval`: the relation vector of the tower packet
`(ℤ/q)[Y]/(f₀(Y)^D − pU)`, evaluated at an element of a packet of modulus
`p`, is the evaluation of the relation vector of `(ℤ/p)[Y]/(f₀(Y)^D)`.

`tower_residue_hom`: for `I ≤ D`, reduction modulo `p` (`full_hom`) followed
by evaluation at the generator of `(ℤ/p)[Y]/(f₀(Y)^I)` is a coefficient
homomorphism from the tower packet to `(ℤ/p)[Y]/(f₀(Y)^I)`, that is to
`k[X]/(X^I)` with `k = 𝔽_p[w]/(f₀)`. It is stated for the composite body
`composeBody projectBody packedEvalBody`, so the transport theorems for a
coefficient homomorphism apply to it. This is the residue homomorphism of
the repair by the residue field, in the single monic presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (zero_coordinates_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold (packed_zero_coordinates)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self')

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Evaluation at an element of a packet of modulus `p` sees the entries of a vector modulo `p`. -/
theorem packed_eval_entries (p G r T X F V V' : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      rem (entry (Syn.shift V) (var 0)) (Syn.shift p) ≐ rem (entry (Syn.shift V') (var 0)) (Syn.shift p))) :
    Γ ⊢[PRAAx] packedEval p G r T X F V ≐ packedEval p G r T X F V' := by
  have a : Γ ⊢[PRAAx] packedEval p G r T X F (scalarVector p F one V) ≐ packedEval p G r T X F V :=
    (packed_eval_scalar_vector p G r T X F one V hp).eqTrans (monic_eval_reduced _ _ _ _ _ _ _ hp)
  have b : Γ ⊢[PRAAx] packedEval p G r T X F (scalarVector p F one V) ≐
      coeffScale p G one (packedEval p G r T X F V') := by
    refine packed_eval_scale p G r T X F one V' _ hp ?_
    ipra_enter [hi] using [subst_scalarVector]
    refine (scalar_vector_at _ _ _ _ _ hi).eqTrans ?_
    exact (congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans
      ((h.allOpen.wk.impE hi).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _)).eqSymm)
  exact a.eqSymm.eqTrans (b.eqTrans (monic_eval_reduced _ _ _ _ _ _ _ hp))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- Modulo `p`, an entry of the relation vector of the tower packet over `ℤ/q` is the entry of
the relation vector over `ℤ/p`. `P` stands for the coefficient sequence of `f₀^D`. -/
theorem relation_entry (p q F P U0 i : PTm n) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hq1 : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] rem (entry (scalarVector q F one (sumVector q F (scalarVector q F p U0)
        (scalarVector q F (pred q) (scalarVector q F one P)))) i) p ≐
      rem (entry (sumVector p F (digitRows p F zero)
        (scalarVector p F (pred p) (scalarVector p F one P))) i) p := by
  let Lq := scalarVector q F one P
  let Wq := scalarVector q F (pred q) Lq
  let Zq := scalarVector q F p U0
  let Sq := sumVector q F Zq Wq
  let Lp := scalarVector p F one P
  let Wp := scalarVector p F (pred p) Lp
  let Zp := digitRows p F zero
  have red : ∀ x : PTm n, Γ ⊢[PRAAx] rem (rem x q) p ≐ rem x p := fun _ => remdvd hp1 hq1 hd
  have one_red : ∀ x : PTm n, Γ ⊢[PRAAx] rem (one * x) p ≐ rem x p :=
    fun x => congrAp2 remF (one_mul x) (.eqRefl p)
  have lq : Γ ⊢[PRAAx] rem (entry Lq i) p ≐ rem (entry P i) p :=
    (congrAp2 remF (scalar_vector_at q F one P i hi) (.eqRefl p)).eqTrans ((red _).eqTrans (one_red _))
  have hpq : Γ ⊢[PRAAx] rem (pred q) p ≐ rem (pred p) p :=
    hpred.eqTrans (Division.div_mod_of_lt hp1 (Common.pred_lt hp1)).andE₂.eqSymm
  have wq : Γ ⊢[PRAAx] rem (entry Wq i) p ≐ rem (pred p * entry P i) p :=
    (congrAp2 remF (scalar_vector_at q F (pred q) Lq i hi) (.eqRefl p)).eqTrans
      ((red _).eqTrans (rem_mul_congr2 hp1 hpq lq))
  have zq : Γ ⊢[PRAAx] rem (entry Zq i) p ≐ rem zero p :=
    (congrAp2 remF (scalar_vector_at q F p U0 i hi) (.eqRefl p)).eqTrans ((red _).eqTrans
      ((dvd_mul' hp1 (entry U0 i) (dvd_self' hp1)).eqTrans (rem_zero p).eqSymm))
  have sq : Γ ⊢[PRAAx] rem (entry Sq i) p ≐ rem (zero + pred p * entry P i) p :=
    (congrAp2 remF (sum_vector_at q F Zq Wq i hi) (.eqRefl p)).eqTrans
      ((red _).eqTrans (rem_add_congr hp1 zq wq))
  have A : Γ ⊢[PRAAx] rem (entry (scalarVector q F one Sq) i) p ≐ rem (zero + pred p * entry P i) p :=
    (congrAp2 remF (scalar_vector_at q F one Sq i hi) (.eqRefl p)).eqTrans
      ((red _).eqTrans ((one_red _).eqTrans sq))
  have lp : Γ ⊢[PRAAx] rem (entry Lp i) p ≐ rem (entry P i) p :=
    (congrAp2 remF (scalar_vector_at p F one P i hi) (.eqRefl p)).eqTrans
      ((Division.rem_idempotent hp1).eqTrans (one_red _))
  have wp : Γ ⊢[PRAAx] rem (entry Wp i) p ≐ rem (pred p * entry P i) p :=
    (congrAp2 remF (scalar_vector_at p F (pred p) Lp i hi) (.eqRefl p)).eqTrans
      ((Division.rem_idempotent hp1).eqTrans (rem_mul_congr2 hp1 (.eqRefl _) lp))
  have zp : Γ ⊢[PRAAx] rem (entry Zp i) p ≐ rem zero p :=
    congrAp2 remF (zero_coordinates_at Zp F i (packed_zero_coordinates p F) hi) (.eqRefl p)
  have B : Γ ⊢[PRAAx] rem (entry (sumVector p F Zp Wp) i) p ≐ rem (zero + pred p * entry P i) p :=
    (congrAp2 remF (sum_vector_at p F Zp Wp i hi) (.eqRefl p)).eqTrans
      ((Division.rem_idempotent hp1).eqTrans (rem_add_congr hp1 zp wp))
  exact A.eqTrans B.eqSymm

/-- The relation vector of the tower packet over `ℤ/q`, evaluated in a packet of modulus `p`,
is the evaluation of the relation vector of `(ℤ/p)[Y]/(f₀(Y)^D)`. -/
theorem relation_eval (p q F N A D U0 G r T X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFN : Γ ⊢[PRAAx] le F N) :
    Γ ⊢[PRAAx] packedEval p G r T X F
        (coeffScale q F one (substitutionVector q F N A D (coeffScale q F p U0))) ≐
      packedEval p G r T X F (substitutionVector p F N A D (coeffZero p F)) := by
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have lvq := low_power_vector q F N A D hq hF hFN
  have lvp := low_power_vector p F N A D hp hF hFN
  have cq : Γ ⊢[PRAAx] coeffScale q F one (substitutionVector q F N A D (coeffScale q F p U0)) ≐
      coeffScale q F one (coeffAdd q F (coeffScale q F p U0)
        (coeffScale q F (pred q) (coeffScale q F one (scalarPow N A D)))) :=
    scalar_right_congr q F one (sum_congr q F (.eqRefl _) (scalar_right_congr q F (pred q) lvq))
  have cp : Γ ⊢[PRAAx] substitutionVector p F N A D (coeffZero p F) ≐
      coeffAdd p F (coeffZero p F) (coeffScale p F (pred p) (coeffScale p F one (scalarPow N A D))) :=
    sum_congr p F (.eqRefl _) (scalar_right_congr p F (pred p) lvp)
  refine (monic_eval_congr p G r T X F cq).eqTrans (Prf.eqTrans ?_ (monic_eval_congr p G r T X F cp).eqSymm)
  simp only [CoordinateCoefficients.coordinate_scale, CoordinateCoefficients.coordinate_add,
    CoordinateCoefficients.coordinate_zero]
  refine packed_eval_entries p G r T X F _ _ posp ?_
  ipra_enter [hi] with [hp,hq,hd,hpred] using [subst_scalarVector,subst_sumVector,subst_digitRows]
  exact relation_entry _ _ _ _ _ _ (Common.pos_of_two_le hp) (Common.pos_of_two_le hq) hd hpred hi

variable [PackedMonicCoefficients]

/-- The residue map of the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − pU)`: reduction modulo `p` followed
by evaluation at the generator of `(ℤ/p)[Y]/(f₀(Y)^I)`, `I ≤ D`, is a coefficient homomorphism. -/
theorem tower_residue_hom (p q F G N A D I E a S t T U0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hA : Γ ⊢[PRAAx] jetVanishAbove p G N (scalarImage p G N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage p G N A) a ≐ basis p G zero) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let R' := LeanProofs.IPRA.Algebra.FiniteAlgebra.residueRelation q p F R
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T
      (pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)) := by
  intro R R' r
  have posp := le_trans Common.one_le_two hp
  have posq := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have hFN : Γ ⊢[PRAAx] le F N := le_of_lt (le_of_lt size)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hR' : Γ ⊢[PRAAx] lt R' (pw p F) :=
    LeanProofs.IPRA.Algebra.FiniteAlgebra.residue_relation_lt q p F R posp
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have red := PackedMonicCoefficients.full_hom q p F R S t hq hp hd hF1 hR
  let X := basis p G one
  -- the relation vector of the reduced packet is the reduction of the relation vector
  have gen : Γ ⊢[PRAAx] inst2 projectBody (basis q F one) (pairT p F) ≐ basis p F one :=
    (project_body p F _).eqTrans
      (LeanProofs.IPRA.Algebra.FiniteAlgebra.project_basis p q F F one hp hq (le_refl F))
  have vec : Γ ⊢[PRAAx] coeffPower p F R' t (basis p F one) F ≐
      scalarVector p F one (coeffScale q F one (substitutionVector q F N A D (coeffScale q F p U0))) :=
    (coeff_power_congr p F R' t gen.eqSymm (.eqRefl F)).eqTrans
      ((coeff_map_power projectBody q F R S p F R' t (pairT p F) (basis q F one) F red).eqSymm.eqTrans
        ((congrInst2 projectBody (MonicCoefficients.generator_vector q F S _ hq hF) (.eqRefl _)).eqTrans
          (project_body p F _)))
  -- the relation of the packet of prime modulus, evaluated at the generator of the truncation
  have gv := MonicCoefficients.generator_vector p F S (substitutionVector p F N A D (coeffZero p F)) hp hF
  have bridge : Γ ⊢[PRAAx] packedEval p G r T X F (substitutionVector p F N A D (coeffZero p F)) ≐
      packedEval p G r T X F (coeffPower p F
        (generatorRelation p F (substitutionVector p F N A D (coeffZero p F))) S (basis p F one) F) := by
    refine Prf.eqSymm ((monic_eval_congr p G r T X F gv).eqTrans ?_)
    rw [CoordinateCoefficients.coordinate_scale]
    exact (packed_eval_scalar_vector p G r T X F one _ posp).eqTrans (monic_eval_reduced _ _ _ _ _ _ _ posp)
  have root : Γ ⊢[PRAAx] packedEval p G r T X F (coeffPower p F R' t (basis p F one) F) ≐
      coeffPower p G r T X F :=
    (monic_eval_congr p G r T X F vec).eqTrans
      ((packed_eval_scalar_vector p G r T X F one _ posp).eqTrans
        ((monic_eval_reduced _ _ _ _ _ _ _ posp).eqTrans
          ((relation_eval p q F N A D U0 G r T X hp hq hd hpred hF hFN).eqTrans
            (bridge.eqTrans
              (tower_truncation_root p F G N A D I E a S T hp hF hFD size hG hGI hIE hA top)))))
  have ev := MonicCoefficients.monic_eval_hom p F R' t G r T X hp hF hR' hG1 hr root
  exact coeff_hom_comp projectBody packedEvalBody q F R S p F R' t p G r T (pairT p F)
    (packedEvalData p G r T X F) red ev

#print axioms packed_eval_entries
#print axioms relation_entry
#print axioms relation_eval
#print axioms tower_residue_hom

end LeanProofs.IPRA.Algebra.FiniteSeries
