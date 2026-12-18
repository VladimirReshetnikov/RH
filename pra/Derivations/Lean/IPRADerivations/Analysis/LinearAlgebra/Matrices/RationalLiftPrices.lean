import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftRawImage

/-! # Exact prices for archimedean and local lift tests

Separate the metric and lattice data from their numerical upper
bounds. The displayed expressions are the least admissible prices
for each entry, even when a local valuation has negative sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_refl)
open RationalArithmetic (multiply)
open RationalDivision (positive divide)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (restrictionCost)
open RationalLocalInversion (scaleMat)
open RationalLogarithmRate (under)
open RationalMatrixAlgebra (integralRect matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : Lift n} {P : Partner n}
  {x D p S t t' : PTm n} {a b price : ZT n}

def energyInputs (L : Lift n) (x D : PTm n) (a b : ZT n) :=
  symmetric L.H L.m ⋏ positivePivots L.H L.m ⋏ nonzero L.gram ⋏
  nonzero (determinant (pairing L.H L.V L.U L.m L.k) L.k) ⋏ positive x ⋏
  loewnerLe (metricGram L.H (matMul L.U L.V L.m L.m L.k) L.m L.k)
    (scaleMat (multiply x x) (metricGram L.H L.V L.m L.k) L.k L.k) L.k ⋏
  under (zabs (numeratorOf x)) (denominatorOf x) D a ⋏
  under (zabs (numeratorOf L.M)) (denominatorOf L.M) D b

def energyPrice (L : Lift n) (a b : ZT n) := ZT.ofNat L.k*(a+b)

theorem energy_iff :
    (Γ ⊢[PRAAx] L.energy x D a b price) ↔
    (Γ ⊢[PRAAx] L.energyInputs x D a b ⋏ zle (L.energyPrice a b) price) := by
  constructor
  · intro h
    unfold energy at h
    ipra_rcases h as ⟨hs,hp,hg,ha,hx,bound,small,other,cost⟩
    exact .andI (.andI hs (.andI hp (.andI hg (.andI ha (.andI hx (.andI bound
      (.andI small other))))))) cost
  · intro h
    have data := h.andE₁
    unfold energyInputs at data
    ipra_rcases data as ⟨hs,hp,hg,ha,hx,bound,small,other⟩
    exact .andI hs (.andI hp (.andI hg (.andI ha (.andI hx (.andI bound
      (.andI small (.andI other h.andE₂)))))))

def pairingInputs (L : Lift n) (P : Partner n) (p : PTm n) :=
  symmetric L.H L.m ⋏ positivePivots L.H L.m ⋏ symmetric P.H P.m ⋏ positivePivots P.H P.m ⋏
  nonzero P.ρ ⋏ nonzero L.M ⋏
  matEq (pairing P.H P.V P.U P.m L.k)
    (scaleMat P.ρ (pairing L.H L.V L.U L.m L.k) L.k L.k) L.k L.k ⋏
  nonzero (determinant (pairing L.H L.V L.U L.m L.k) L.k) ⋏
  fullColumns P.F P.m P.d ⋏ integralRect p P.U P.m P.m ⋏
  matEq (matMul P.F P.X P.m P.d L.k) (matMul P.U P.V P.m P.m L.k) P.m L.k

def pairingPrice (L : Lift n) (P : Partner n) (p S t t' : PTm n) :=
  let cost := restrictionCost p (metricProjector P.H P.V P.m L.k) P.F P.m P.m P.d
  ZT.ofNat S*(ZT.ofNat cost + value p t - value p t' -
    ZT.ofNat L.k*value p (divide L.M P.ρ))

theorem pairing_iff :
    (Γ ⊢[PRAAx] L.pairingTests P p S t t' price) ↔
    (Γ ⊢[PRAAx] L.pairingInputs P p ⋏ zle (L.pairingPrice P p S t t') price) := by
  constructor
  · intro h
    dsimp only [pairingTests] at h
    ipra_rcases h as ⟨hs,hp,gs,gp,hr,hm,pair,ha,hf,hu,im,cost⟩
    exact .andI (.andI hs (.andI hp (.andI gs (.andI gp (.andI hr (.andI hm
      (.andI pair (.andI ha (.andI hf (.andI hu im)))))))))) cost
  · intro h
    have data := h.andE₁
    unfold pairingInputs at data
    ipra_rcases data as ⟨hs,hp,gs,gp,hr,hm,pair,ha,hf,hu,im⟩
    exact .andI hs (.andI hp (.andI gs (.andI gp (.andI hr (.andI hm
      (.andI pair (.andI ha (.andI hf (.andI hu (.andI im h.andE₂))))))))))

variable {Δ : List (Fm PTm 1)}

def energyRow (L : Lift 2) (a b : ZB) (u : PTm 1) : ZB :=
  let e := (L.atEntry (var 0) (Syn.shift u)).energyPrice (a.val (var 0) (var 1)) (b.val (var 0) (var 1))
  ⟨e.pos,e.neg⟩

def energyData (L : Lift 2) (x : PTm 2) (a b : ZB) (N u D : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (L.atEntry (var 0) (Syn.shift u)).energyInputs (inst2 x (var 0) (Syn.shift u)) (Syn.shift D)
      (a.val (var 0) (var 1)) (b.val (var 0) (var 1)))

theorem energies_exact {L : Lift 2} {a b : ZB} {x : PTm 2} {N u D : PTm 1}
    (h : Δ ⊢[PRAAx] L.energyData x a b N u D) :
    Δ ⊢[PRAAx] L.energies x a b (L.energyRow a b u) N u D (var 0) := by
  unfold energies
  ipra_enter [hi]
  apply energy_iff.mpr
  refine .andI (h.allOpen.wk.impE hi) ?_
  change _ ⊢[PRAAx] zle _ ((L.energyRow a b u).val (var 0) (var 1))
  simp only [energyRow,ZB.val,inst2_vars]
  exact zle_refl _

#print axioms energy_iff
#print axioms pairing_iff
#print axioms energies_exact

end LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift
