import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussMinimum

/-! On a fixed convolution diagonal the index tilts cancel. A change of the left index makes the inequality strict, even when several coefficients attain the same weighted valuation. -/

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
open TerminalLatticeChart (higher barrier barrier_iff subst_barrier)
open TerminalIndexedFactors (factors)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagonal (m i j k l : PTm n) (x y u v : ZT n)
    (hi : Γ ⊢[PRAAx] le i m) (hk : Γ ⊢[PRAAx] le k m) (ne : Γ ⊢[PRAAx] neg (k ≐ i))
    (eq : Γ ⊢[PRAAx] i+j ≐ k+l)
    (left : Γ ⊢[PRAAx] zle (tilt m zero i x) (tilt m zero k u))
    (right : Γ ⊢[PRAAx] zle (tilt m zero j y) (tilt m zero l v)) :
    Γ ⊢[PRAAx] zle (x+y+ZT.ofNat one) (u+v) := by
  have h := strict_tilt _ _ _ _ _ hi hk ne left
  unfold tilt at h right
  apply discrete _ _ m
  ipra_zle zsl h + zsl right with -natEq eq

theorem unweight (p a b i j k l x y u v : PTm n)
    (eq : Γ ⊢[PRAAx] i+j ≐ k+l)
    (h : Γ ⊢[PRAAx] zle (cost p a b i x+cost p a b j y+ZT.ofNat one)
      (cost p a b k u+cost p a b l v)) :
    Γ ⊢[PRAAx] zle (value p x+value p y+ZT.ofNat one) (value p u+value p v) := by
  let w : ZT n := ⟨a,b⟩
  have shift : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (i+j)*w) (ZT.ofNat (k+l)*w) := by
    apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq eq]
  unfold cost at h
  ipra_zle zsl h with ZT.toZ_eq shift

theorem other_product (p a b i j k l x y u v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] i+j ≐ k+l)
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y)
    (h : Γ ⊢[PRAAx] zle (cost p a b i x+cost p a b j y+ZT.ofNat one)
      (cost p a b k u+cost p a b l v)) :
    Γ ⊢[PRAAx] higher p (multiply x y) (multiply u v) := by
  have h₁ := unweight _ _ _ _ _ _ _ _ _ _ _ eq h
  have left := value_multiply p x y hp hx hy
  unfold higher
  ipra_enter [nz] with [hp,h₁,left]
  have ok := factors u v nz
  have right := value_multiply p u v hp ok.andE₁ ok.andE₂
  refine zle_congr ?_ (ZT.toZ_eq right.andE₂).symm h₁
  rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq left.andE₂,ZT.toZ_add]

#print axioms diagonal
#print axioms unweight
#print axioms other_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
