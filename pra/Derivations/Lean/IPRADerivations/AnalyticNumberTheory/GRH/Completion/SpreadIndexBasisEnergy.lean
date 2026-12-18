import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedGram

/-! # From a single response bound in each class to the selected volume

The bounds on the class template are checked before installing the
support. They apply to every selected column and need be verified only
once per class and embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic (sign subst_sign)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalArithmetic (select_one)
open RationalConstantMatrix (segment subst_segment)
open RationalConvexSecants (scale)
open TableAddress (addresses)
open TerminalGeneratorSide (reference subst_reference)
open TerminalRestrictedMetric (classes subst_classes energy subst_energy)
open TerminalRestrictedResponse (tests subst_tests)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalSourceProjectedCoordinates (projectionFactor subst_projectionFactor)
open TerminalThetaPolynomial (assemble_selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F L m u i P c b N k G X r R o Y j W : PTm n}

def packetsAt (A P c N k G X r o : PTm n) :=
  family A (basisPackets P c k X r o) c N k G X r

def templateEnergy (E A P m i c b N G X R : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  let z := selected (Syn.shift A) (cell (Syn.shift P) (var 0) zero)
    (Syn.shift N) (Syn.shift G) (Syn.shift X)
  TerminalRestrictedMetric.coefficients z (Syn.shift m) (Syn.shift i) (Syn.shift G) ⋏
  tests (Syn.shift E) z (Syn.shift m) (Syn.shift i) (Syn.shift b) (Syn.shift N)
    (Syn.shift G) (Syn.shift X) (Syn.shift R))

ipra_subst packetsAt [subst_family,subst_basisPackets]
ipra_subst templateEnergy [Syn.subst_shift,Syn.shift_subst,subst_selected,subst_cell,
  TerminalRestrictedMetric.subst_coefficients,subst_tests]

theorem packet_attachment (A P N G X o : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] lt p c)
    (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (packetsAt A P c N k G X r o) p j ≐
      attached A (cell P p zero) (addresses o X r) N G X j := by
  refine (column_at _ _ _ _ _ _ _ _ _ _ hp (lt_of_lt_of_le hj hr)).eqTrans ?_
  refine (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hj))).eqTrans ?_
  unfold basisPackets
  ipra_rw [assemble_selected P (addresses o X r) X hp hr hj] using [subst_selected]

theorem basis_classes
    (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (bound : Γ ⊢[PRAAx] rationalLE (RationalColumnMass.mass Y X j) W)
    (pos : Γ ⊢[PRAAx] sign R)
    (h : Γ ⊢[PRAAx] templateEnergy E (pool F m L u) P m i c b N G X R) :
    Γ ⊢[PRAAx] classes E (packetsAt (pool F m L u) P c N k G X r o) m i c b N G X j
      (RationalColumnMass.cost W R) := by
  unfold classes
  ipra_enter [hp] with [hi,hr,hj,stored,bound,pos,h] using [subst_stores,subst_segment,subst_energy,
    TerminalRestrictedMetric.subst_coefficients,subst_rationalLE,RationalColumnMass.subst_mass,
    RationalColumnMass.subst_cost,subst_sign,subst_templateEnergy,subst_packetsAt,subst_cell,subst_pool]
  ipra_scope p sh Δ shifting [E,F,L,m,u,i,P,b,N,G,X,r,R,o,j,W]
  let A := pool F' m' L' u'
  let U := cell P' p zero
  ipra_specialize h at p as pair with [hp] using [templateEnergy]
  have hit := packet_attachment A P' N' G' X' o' hp hr hj
  have payment : Δ ⊢[PRAAx] TerminalRestrictedMass.ready W' R' (RationalColumnMass.cost W' R') :=
    .andI pos (reflexive _)
  have weight := rationalLE_congr (attached_mass F' u' U N' G' hi stored hj).eqSymm (.eqRefl _) bound
  refine .andI ?_ ?_
  · ipra_rw [hit] using [TerminalRestrictedMetric.subst_coefficients]
    exact attached_coefficients _ _ _ _ _ _ _ _ _ pair.andE₁
  · ipra_rw [hit] using [subst_energy]
    exact TerminalRestrictedMass.chain _ _ _ _ _ _ _ _ _ _ _ payment weight
      (attached_tests _ _ _ _ _ _ _ _ _ _ _ _ pair.andE₂)

theorem basis_diagonal
    (hi : Γ ⊢[PRAAx] lt i m) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (pos : Γ ⊢[PRAAx] sign R)
    (h : Γ ⊢[PRAAx] templateEnergy E (pool F m L u) P m i c b N G X R) :
    let A := packetsAt (pool F m L u) P c N k G X r o
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (reference E A m i c b N k G X r) (b*c) zero j)
      (RationalColumnMass.cap Y X (projectionFactor c G) R j) :=
  TerminalRestrictedMetric.selected _ _ _ _ _ _ _ _ _ _ _ _ _ hb hr hj
    (basis_classes hi hr hj stored (reflexive _) pos h)

#print axioms packet_attachment
#print axioms basis_classes
#print axioms basis_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
