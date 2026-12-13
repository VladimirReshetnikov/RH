import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceWorst
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialProductGaussianEmbedding

/-! Give a stored coefficient at distance i from the leading term its homogeneous prime weight. Locate a nonzero coefficient of least weighted valuation using the existing tilted minimizer. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalPrimeValuation (value nonzero value_multiply value_ratio subst_nonzero subst_value)
open TerminalIndexedCharge (weight subst_weight)
open TerminalIndexedValuation (pays subst_pays)
open TerminalLatticeChart (pick pick_ok pick_min tilt subst_tilt strict_tilt)
open TerminalNewtonPrefix (subst_zle)
open PolynomialBisection (zle_congr)
open TerminalLocalIndex (discrete)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (p a b i z : PTm n) := multiply (weight p a b i) z
def cost (p a b i z : PTm n) := value p z + ZT.ofNat i*(⟨a,b⟩ : ZT n)
def pack (p a b P : PTm n) := pairT (pairT p P) (pairT a b)
def row : PTm 2 :=
  let t := fstT (var 1)
  let d := sndT (var 1)
  scaled (fstT t) (fstT d) (sndT d) (var 0) (entry (sndT t) (var 0))

def index (p a b P N m : PTm n) := pick row p m zero zero (pack p a b P) N
def price (p a b P i : PTm n) := cost p a b i (entry P i)

ipra_subst scaled
ipra_subst pack
ipra_subst index [TerminalLatticeChart.subst_pick]
@[simp] theorem subst_cost {l : ℕ} (σ : Fin n → PTm l) (p a b i z : PTm n) :
    ZT.subst σ (cost p a b i z) =
      cost (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ i) (Syn.subst σ z) := by
  simp only [cost,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,subst_value]
  rfl
ipra_subst price

theorem lookup (p a b P i : PTm n) :
    Γ ⊢[PRAAx] inst2 row i (pack p a b P) ≐ scaled p a b i (entry P i) := by
  ipra_eval [row,pack]

theorem weighted (p a b i x : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] nonzero (scaled p a b i x) ⋏ ZT.eq (value p (scaled p a b i x)) (cost p a b i x) := by
  have u := value_ratio p (i*a) (i*b) hp
  have e := value_multiply p (weight p a b i) x hp u.andE₁ hx
  refine .andI e.andE₁ (ZT.derive ?_)
  unfold cost scaled
  rw [ZT.toZ_eq e.andE₂,ZT.toZ_add,weight,ZT.toZ_eq u.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ,Q.mk_mul,map_mul]
  ring

theorem read (p a b P i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero (entry P i)) :
    let z := inst2 row i (pack p a b P)
    Γ ⊢[PRAAx] nonzero z ⋏ ZT.eq (value p z) (price p a b P i) := by
  dsimp only
  ipra_rw [lookup]
  exact weighted _ _ _ _ _ hp hx

#print axioms lookup
#print axioms weighted
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
