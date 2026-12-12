import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPrimitiveLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPairSeparation
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeSeparationReciprocal
import IPRADerivations.Core.LogicTactics

/-! The actual primitive phase list has the length, bounds and pair
separation needed for the native Vandermonde estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveNodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalLowerBounds (lower_congr name_lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSeparatedDeflation (separation separationFrom)
open GaussianRationalSyntheticDivision (qsub_congr)
open TerminalVacuumCyclotomicPairSeparation (clock denominator denominator_positive sample_gap)
open TerminalVacuumCyclotomicPowers (generator cap)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label below increasing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := rootSample (fstT (var 1)) (sndT (var 1)) (label (sndT (var 1)) (var 0))

def nodes (p P : PTm n) := sequence body (phi P) (pairT p P)

ipra_subst nodes [phi,subst_ap2]

private theorem subst_pairDenominator {m : ℕ} (σ : Fin n → PTm m) (P : PTm n) :
    Syn.subst σ (denominator P) = denominator (Syn.subst σ P) := by
  simp only [denominator,TerminalVacuumCyclotomicPairSeparation.productDenominator,
    CharacterRootSeparation.separationDenominator,CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterFactors.separationFactor,cap,pw,two,one,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,PTm.subst_mul,subst_ap2]

private theorem subst_pairClock {m : ℕ} (σ : Fin n → PTm m) (P : PTm n) :
    Syn.subst σ (clock P) = clock (Syn.subst σ P) := by
  simp only [clock,TerminalVacuumCyclotomicPairSeparation.bits,TerminalVacuumCyclotomicPairSeparation.charge,
    CharacterRootSeparation.separationPrecision,CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterRootComplement.complementProductBudget,CharacterRootPhaseCutoffs.productBudget,
    CharacterCyclicRootMultiplication.cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,GaussianRootSchedule.subst_binaryLength,
    subst_pairDenominator,pw,two,one,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,PTm.subst_add,PTm.subst_mul,subst_ap2]

theorem nodes_length (p P : PTm n) : Γ ⊢[PRAAx] length (nodes p P) ≐ phi P :=
  Foundations.MasterCertificate.sequence_length _ _ _

theorem node_at (p P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (nodes p P) i ≐ rootSample p P (label P i) := by
  refine (sequence_decode body hi).eqTrans ?_
  simp only [body,inst2,subst_rootSample,subst_label,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rootSample (var 0) (var 1) (label (var 1) (var 2)) : PTm 3)
    with [fst_pair p P,snd_pair p P,.eqRefl i] using [subst_rootSample,subst_label]

/-- The observation at each compact address is the actual generator
at the corresponding unit address. -/
theorem generator_at (p P i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (nodes p P) i ≐ generator p P (label P i) := by
  refine (node_at p P i hi).eqTrans ?_
  unfold generator
  have residue := (Division.div_mod_of_lt (Common.pos_of_one_le hP) (below P i hi)).andE₂
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,residue.eqSymm] using [subst_rootSample]

theorem node_bound (p P i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] bounded (entry (nodes p P) i) cap one :=
  bound_congr (node_at p P i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (CharacterRootWrappedProduct.root_sample_bounded p P (label P i) hP (le_of_lt (below P i hi)))

/-- All primitive evaluation nodes have the same positive lower gap
at every observation after the conductor's separation clock. -/
theorem separation_at (p P : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (clock P) p) :
    Γ ⊢[PRAAx] separation (nodes p P) (denominator P) := by
  unfold separation separationFrom
  ipra_enter [range,order] with [hP,hp] using [subst_nodes,subst_pairDenominator,subst_pairClock,subst_length]
  ipra_scope [i,j] sh Δ shifting [p,P]
  have hj := lt_congr (.eqRefl _) (nodes_length p' P') range
  have hi := lt_of_lt_of_le order (le_of_lt hj)
  have addr := increasing P' i j order hj
  have gap := sample_gap p' P' (label P' i) (label P' j) hP addr (below P' j hj) hp
  have read := qsub_congr (node_at p' P' j hj) (node_at p' P' i hi)
  exact name_lower _ one _ (le_refl _) (denominator_positive P' hP)
    (lower_congr read.eqSymm (.eqRefl _) (.eqRefl _) gap)

#print axioms generator_at
#print axioms separation_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveNodes
