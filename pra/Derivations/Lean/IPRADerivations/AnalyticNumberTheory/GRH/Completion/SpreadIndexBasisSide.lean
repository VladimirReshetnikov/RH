import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisAuxiliary

/-! # Bound a Gram side before installing the selected columns

The primary price is a product of individual squared support masses.
A caller may instead supply a common mass bound and pay its rank power.
The auxiliary price refers to the original packet table in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open GaussianPositiveRealArithmetic (sign subst_sign)
open RationalArgmin (rationalLE transitive subst_rationalLE)
open RationalColumnMass (mass subst_mass subst_bounded subst_cost subst_price)
open RationalConstantMatrix (segment subst_segment)
open TerminalGeneratorSide (reference bounds subst_reference)
open TerminalRestrictedMetric (subst_classes)
open TerminalRowGramMixedHadamard (auxiliaryColumns subst_auxiliaryColumns)
open TerminalSourceProjectedCoordinates (projectionFactor subst_projectionFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F L m u i P c b N k G X r R o Y W V M : PTm n}

def basisPrice (Y X c G r R W V : PTm n) :=
  rationalLE (RationalColumnMass.price Y X (projectionFactor c G) R r) V ⋎
    (RationalColumnMass.bounded Y X r W ⋏
      TerminalRestrictedGram.price c G r (RationalColumnMass.cost W R) V)

def packetTests (E A P m c b N k G X r R M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    templateEnergy (Syn.shift E) (Syn.shift A) (Syn.shift P) (Syn.shift m) (var 0)
      (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift R) ⋏
    auxiliaryColumns one (reference (Syn.shift E)
      (family (Syn.shift A) (Syn.shift P) (Syn.shift c) (Syn.shift N) (Syn.shift k)
        (Syn.shift G) (Syn.shift X) (Syn.shift r))
      (Syn.shift m) (var 0) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k)
      (Syn.shift G) (Syn.shift X) (Syn.shift r))
      (Syn.shift b*Syn.shift c) (Syn.shift k) (Syn.shift r) zero (Syn.shift M))

ipra_subst basisPrice [TerminalRestrictedGram.subst_price]
ipra_subst packetTests [Syn.subst_shift,Syn.shift_subst]

theorem basis_label
    (hi : Γ ⊢[PRAAx] lt i m) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le r k) (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (pos : Γ ⊢[PRAAx] sign R) (pay : Γ ⊢[PRAAx] basisPrice Y X c G r R W V)
    (h : Γ ⊢[PRAAx] templateEnergy E (pool F m L u) P m i c b N G X R)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns one (reference E
      (family (pool F m L u) P c N k G X r) m i c b N k G X r) (b*c) k r zero M) :
    let A := packetsAt (pool F m L u) P c N k G X r o
    Γ ⊢[PRAAx] TerminalGramCompletion.side one (reference E A m i c b N k G X r) (b*c) k r zero V M := by
  intro A
  have tail := auxiliary_before_basis E _ P m i N G X o aux
  unfold basisPrice at pay
  ipra_cases pay as [prod,uniform] with [hi,hb,hr,stored,pos,h,tail]
  · refine .andI (transitive (RationalColumnMass.hadamard one _ _ _ _ _ _ _ _ ?_) prod) tail
    ipra_enter [hj] with [hi,hb,hr,stored,pos,h] using [A,subst_reference,subst_templateEnergy,
      subst_packetsAt,subst_pool,subst_stores,subst_segment,subst_sign,subst_projectionFactor,
      RationalColumnMass.subst_cap,TerminalRowGramDiagonal.subst_diagonalValue]
    exact basis_diagonal hi hb hr hj stored pos h
  · refine TerminalRestrictedGram.per_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hr uniform.andE₂ ?_ tail
    have caps := uniform.andE₁
    unfold TerminalRestrictedGram.rows
    ipra_enter [hj] with [hi,hr,stored,pos,h,caps] using [A,subst_templateEnergy,subst_packetsAt,
      subst_pool,subst_stores,subst_segment,subst_sign,subst_bounded,subst_classes,subst_cost]
    ipra_specialize caps at (var 0) as bound with [hj] using [RationalColumnMass.bounded]
    exact basis_classes hi hr hj stored bound pos h

theorem basis_bounds
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (pos : Γ ⊢[PRAAx] sign R) (pay : Γ ⊢[PRAAx] basisPrice Y X c G r R W V)
    (h : Γ ⊢[PRAAx] packetTests E (pool F m L u) P m c b N k G X r R M) :
    Γ ⊢[PRAAx] bounds E (packetsAt (pool F m L u) P c N k G X r o) m c b N k G X r V M := by
  unfold bounds
  ipra_enter [hi] with [hb,hr,stored,pos,pay,h] using [subst_reference,subst_packetsAt,
    subst_pool,subst_stores,subst_segment,subst_sign,subst_basisPrice,subst_packetTests,
    TerminalGramCompletion.subst_side]
  ipra_specialize h at (var 0) as test with [hi] using [packetTests]
  exact basis_label hi hb hr stored pos pay test.andE₁ test.andE₂

#print axioms basis_label
#print axioms basis_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
