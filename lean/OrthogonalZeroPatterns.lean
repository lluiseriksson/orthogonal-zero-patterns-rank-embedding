/-
  OrthogonalZeroPatterns.lean
  Pure-Init Lean 4.36.0 formalization (no Mathlib, no sorry/admit/native_decide,
  zero Classical.choice, standard axioms subset of {propext, Quot.sound}) for:
    "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
     ETR-Completeness of Orthogonal Support Realizability"
  Author: Lluis Eriksson
-/

namespace OrthogonalZeroPatterns

-- ============================================================================
-- PART I. Minimal Algebraic Structures in Pure Init
-- ============================================================================

class StarRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  star : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  star_invol : ∀ a, star (star a) = a
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_neg : ∀ a, star (neg a) = neg (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_zero : star zero = zero
  star_one : star one = one

namespace StarRing

variable {R : Type u} [StarRing R]

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  have h1 : add (mul a b) (mul (neg a) b) = zero := by
    rw [← right_distrib, add_neg, zero_mul]
  have h2 : add (neg (mul a b)) (add (mul a b) (mul (neg a) b)) = add (neg (mul a b)) zero := by
    rw [h1]
  rw [← add_assoc, add_comm (neg (mul a b)) (mul a b), add_neg, zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h1 : add (mul a b) (mul a (neg b)) = zero := by
    rw [← left_distrib, add_neg, mul_zero]
  have h2 : add (neg (mul a b)) (add (mul a b) (mul a (neg b))) = add (neg (mul a b)) zero := by
    rw [h1]
  rw [← add_assoc, add_comm (neg (mul a b)) (mul a b), add_neg, zero_add, add_zero] at h2
  exact h2

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = zero := add_neg (neg a)
  have h2 : add a (add (neg a) (neg (neg a))) = add a zero := by rw [h]
  rw [← add_assoc, add_neg, zero_add, add_zero] at h2
  exact h2

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

end StarRing

-- ============================================================================
-- PART II. Universal 3-Block Halmos-SVD Hermitian Unitarity Identities
-- ============================================================================

/-- A 3x3 block matrix over an involutive ring (modeling M_n blocks in the
    Universal Symmetric/Hermitian Rank-Embedding Theorem). -/
structure Block3 (R : Type u) where
  b11 : R
  b12 : R
  b13 : R
  b21 : R
  b22 : R
  b23 : R
  b31 : R
  b32 : R
  b33 : R

namespace Block3

variable {R : Type u} [StarRing R]

open StarRing

def star3 (M : Block3 R) : Block3 R :=
  { b11 := star M.b11, b12 := star M.b21, b13 := star M.b31
    b21 := star M.b12, b22 := star M.b22, b23 := star M.b32
    b31 := star M.b13, b32 := star M.b23, b33 := star M.b33 }

def mul3 (X Y : Block3 R) : Block3 R :=
  let ip (a1 a2 a3 b1 b2 b3 : R) := add (add (mul a1 b1) (mul a2 b2)) (mul a3 b3)
  { b11 := ip X.b11 X.b12 X.b13 Y.b11 Y.b21 Y.b31
    b12 := ip X.b11 X.b12 X.b13 Y.b12 Y.b22 Y.b32
    b13 := ip X.b11 X.b12 X.b13 Y.b13 Y.b23 Y.b33
    b21 := ip X.b21 X.b22 X.b23 Y.b11 Y.b21 Y.b31
    b22 := ip X.b21 X.b22 X.b23 Y.b12 Y.b22 Y.b32
    b23 := ip X.b21 X.b22 X.b23 Y.b13 Y.b23 Y.b33
    b31 := ip X.b31 X.b32 X.b33 Y.b11 Y.b21 Y.b31
    b32 := ip X.b31 X.b32 X.b33 Y.b12 Y.b22 Y.b32
    b33 := ip X.b31 X.b32 X.b33 Y.b13 Y.b23 Y.b33 }

def id3 : Block3 R :=
  { b11 := one, b12 := zero, b13 := zero
    b21 := zero, b22 := one, b23 := zero
    b31 := zero, b32 := zero, b33 := one }

/-- Universal 3-block Halmos-SVD matrix X from Theorem 1(c). -/
def halmosBlock (U1 U2 Lam Sq Q1 Q2 : R) : Block3 R :=
  { b11 := mul (mul U1 Lam) (star U1)
    b12 := mul U2 Q1
    b13 := mul (mul U1 Sq) Q2
    b21 := mul (star Q1) (star U2)
    b22 := zero
    b23 := zero
    b31 := mul (star Q2) (mul Sq (star U1))
    b32 := zero
    b33 := neg (mul (mul (star Q2) Lam) Q2) }

/-- Theorem (Halmos 3-Block Hermitianity): X^* = X whenever Lam^* = Lam and Sq^* = Sq. -/
theorem halmos_is_hermitian (U1 U2 Lam Sq Q1 Q2 : R)
    (hLam : star Lam = Lam) (hSq : star Sq = Sq) :
    star3 (halmosBlock U1 U2 Lam Sq Q1 Q2) = halmosBlock U1 U2 Lam Sq Q1 Q2 := by
  unfold star3 halmosBlock
  simp only [star_mul, star_invol, star_zero, star_neg, hLam, hSq, mul_assoc]

/-- Theorem (Halmos 3-Block Unitarity): X^2 = I under exact SVD-block identities. -/
theorem halmos_is_involutory (U1 U2 Lam Sq Q1 Q2 : R)
    (hU1 : mul (star U1) U1 = one)
    (hU2 : mul (star U2) U2 = one)
    (hU12 : mul (star U1) U2 = zero)
    (hComp : add (mul U1 (star U1)) (mul U2 (star U2)) = one)
    (hQ1_l : mul (star Q1) Q1 = one)
    (hQ1_r : mul Q1 (star Q1) = one)
    (hQ2_l : mul (star Q2) Q2 = one)
    (hQ2_r : mul Q2 (star Q2) = one)
    (hComm : mul Lam Sq = mul Sq Lam)
    (hPyth : add (mul Lam Lam) (mul Sq Sq) = one) :
    mul3 (halmosBlock U1 U2 Lam Sq Q1 Q2) (halmosBlock U1 U2 Lam Sq Q1 Q2) = id3 := by
  have hU21 : mul (star U2) U1 = zero := by
    have h := congrArg star hU12
    rw [star_mul, star_invol, star_zero] at h
    exact h
  unfold mul3 halmosBlock id3
  dsimp only
  have e11 : add (add (mul (mul (mul U1 Lam) (star U1)) (mul (mul U1 Lam) (star U1)))
                      (mul (mul U2 Q1) (mul (star Q1) (star U2))))
                 (mul (mul (mul U1 Sq) Q2) (mul (star Q2) (mul Sq (star U1)))) = one := by
    have t1 : mul (mul (mul U1 Lam) (star U1)) (mul (mul U1 Lam) (star U1))
            = mul (mul U1 (mul Lam Lam)) (star U1) := by
      calc mul (mul (mul U1 Lam) (star U1)) (mul (mul U1 Lam) (star U1))
          = mul (mul U1 Lam) (mul (mul (star U1) U1) (mul Lam (star U1))) := by simp only [mul_assoc]
        _ = mul (mul U1 Lam) (mul one (mul Lam (star U1))) := by rw [hU1]
        _ = mul (mul U1 (mul Lam Lam)) (star U1) := by rw [one_mul]; simp only [mul_assoc]
    have t2 : mul (mul U2 Q1) (mul (star Q1) (star U2)) = mul U2 (star U2) := by
      calc mul (mul U2 Q1) (mul (star Q1) (star U2))
          = mul U2 (mul (mul Q1 (star Q1)) (star U2)) := by simp only [mul_assoc]
        _ = mul U2 (mul one (star U2)) := by rw [hQ1_r]
        _ = mul U2 (star U2) := by rw [one_mul]
    have t3 : mul (mul (mul U1 Sq) Q2) (mul (star Q2) (mul Sq (star U1)))
            = mul (mul U1 (mul Sq Sq)) (star U1) := by
      calc mul (mul (mul U1 Sq) Q2) (mul (star Q2) (mul Sq (star U1)))
          = mul (mul U1 Sq) (mul (mul Q2 (star Q2)) (mul Sq (star U1))) := by simp only [mul_assoc]
        _ = mul (mul U1 Sq) (mul one (mul Sq (star U1))) := by rw [hQ2_r]
        _ = mul (mul U1 (mul Sq Sq)) (star U1) := by rw [one_mul]; simp only [mul_assoc]
    rw [t1, t2, t3]
    calc add (add (mul (mul U1 (mul Lam Lam)) (star U1)) (mul U2 (star U2)))
             (mul (mul U1 (mul Sq Sq)) (star U1))
        = add (add (mul (mul U1 (mul Lam Lam)) (star U1)) (mul (mul U1 (mul Sq Sq)) (star U1)))
              (mul U2 (star U2)) := by
            rw [add_assoc, add_comm (mul U2 (star U2)), ← add_assoc]
      _ = add (mul (mul U1 (add (mul Lam Lam) (mul Sq Sq))) (star U1)) (mul U2 (star U2)) := by
            rw [← right_distrib, ← left_distrib]
      _ = add (mul (mul U1 one) (star U1)) (mul U2 (star U2)) := by rw [hPyth]
      _ = add (mul U1 (star U1)) (mul U2 (star U2)) := by rw [mul_one]
      _ = one := hComp
  have e12 : add (add (mul (mul (mul U1 Lam) (star U1)) (mul U2 Q1))
                      (mul (mul U2 Q1) zero))
                 (mul (mul (mul U1 Sq) Q2) zero) = zero := by
    have t1 : mul (mul (mul U1 Lam) (star U1)) (mul U2 Q1) = zero := by
      calc mul (mul (mul U1 Lam) (star U1)) (mul U2 Q1)
          = mul (mul U1 Lam) (mul (mul (star U1) U2) Q1) := by simp only [mul_assoc]
        _ = mul (mul U1 Lam) (mul zero Q1) := by rw [hU12]
        _ = zero := by rw [zero_mul, mul_zero]
    rw [t1, mul_zero, mul_zero, zero_add, zero_add]
  have e13 : add (add (mul (mul (mul U1 Lam) (star U1)) (mul (mul U1 Sq) Q2))
                      (mul (mul U2 Q1) zero))
                 (mul (mul (mul U1 Sq) Q2) (neg (mul (mul (star Q2) Lam) Q2))) = zero := by
    have t1 : mul (mul (mul U1 Lam) (star U1)) (mul (mul U1 Sq) Q2)
            = mul (mul U1 (mul Lam Sq)) Q2 := by
      calc mul (mul (mul U1 Lam) (star U1)) (mul (mul U1 Sq) Q2)
          = mul (mul U1 Lam) (mul (mul (star U1) U1) (mul Sq Q2)) := by simp only [mul_assoc]
        _ = mul (mul U1 Lam) (mul one (mul Sq Q2)) := by rw [hU1]
        _ = mul (mul U1 (mul Lam Sq)) Q2 := by rw [one_mul]; simp only [mul_assoc]
    have t3 : mul (mul (mul U1 Sq) Q2) (neg (mul (mul (star Q2) Lam) Q2))
            = neg (mul (mul U1 (mul Sq Lam)) Q2) := by
      rw [mul_neg]
      apply congrArg neg
      calc mul (mul (mul U1 Sq) Q2) (mul (mul (star Q2) Lam) Q2)
          = mul (mul U1 Sq) (mul (mul Q2 (star Q2)) (mul Lam Q2)) := by simp only [mul_assoc]
        _ = mul (mul U1 Sq) (mul one (mul Lam Q2)) := by rw [hQ2_r]
        _ = mul (mul U1 (mul Sq Lam)) Q2 := by rw [one_mul]; simp only [mul_assoc]
    rw [t1, mul_zero, add_zero, t3, hComm, add_neg]
  have e21 : add (add (mul (mul (star Q1) (star U2)) (mul (mul U1 Lam) (star U1)))
                      (mul zero (mul (star Q1) (star U2))))
                 (mul zero (mul (star Q2) (mul Sq (star U1)))) = zero := by
    have t1 : mul (mul (star Q1) (star U2)) (mul (mul U1 Lam) (star U1)) = zero := by
      calc mul (mul (star Q1) (star U2)) (mul (mul U1 Lam) (star U1))
          = mul (star Q1) (mul (mul (star U2) U1) (mul Lam (star U1))) := by simp only [mul_assoc]
        _ = mul (star Q1) (mul zero (mul Lam (star U1))) := by rw [hU21]
        _ = zero := by rw [zero_mul, mul_zero]
    rw [t1, zero_mul, zero_mul, zero_add, zero_add]
  have e22 : add (add (mul (mul (star Q1) (star U2)) (mul U2 Q1))
                      (mul zero zero))
                 (mul zero zero) = one := by
    have t1 : mul (mul (star Q1) (star U2)) (mul U2 Q1) = one := by
      calc mul (mul (star Q1) (star U2)) (mul U2 Q1)
          = mul (star Q1) (mul (mul (star U2) U2) Q1) := by simp only [mul_assoc]
        _ = mul (star Q1) (mul one Q1) := by rw [hU2]
        _ = mul (star Q1) Q1 := by rw [one_mul]
        _ = one := hQ1_l
    rw [t1, zero_mul, add_zero, add_zero]
  have e23 : add (add (mul (mul (star Q1) (star U2)) (mul (mul U1 Sq) Q2))
                      (mul zero zero))
                 (mul zero (neg (mul (mul (star Q2) Lam) Q2))) = zero := by
    have t1 : mul (mul (star Q1) (star U2)) (mul (mul U1 Sq) Q2) = zero := by
      calc mul (mul (star Q1) (star U2)) (mul (mul U1 Sq) Q2)
          = mul (star Q1) (mul (mul (star U2) U1) (mul Sq Q2)) := by simp only [mul_assoc]
        _ = mul (star Q1) (mul zero (mul Sq Q2)) := by rw [hU21]
        _ = zero := by rw [zero_mul, mul_zero]
    rw [t1, zero_mul, zero_mul, zero_add, zero_add]
  have e31 : add (add (mul (mul (star Q2) (mul Sq (star U1))) (mul (mul U1 Lam) (star U1)))
                      (mul zero (mul (star Q1) (star U2))))
                 (mul (neg (mul (mul (star Q2) Lam) Q2)) (mul (star Q2) (mul Sq (star U1)))) = zero := by
    have t1 : mul (mul (star Q2) (mul Sq (star U1))) (mul (mul U1 Lam) (star U1))
            = mul (star Q2) (mul (mul Sq Lam) (star U1)) := by
      calc mul (mul (star Q2) (mul Sq (star U1))) (mul (mul U1 Lam) (star U1))
          = mul (star Q2) (mul Sq (mul (mul (star U1) U1) (mul Lam (star U1)))) := by simp only [mul_assoc]
        _ = mul (star Q2) (mul Sq (mul one (mul Lam (star U1)))) := by rw [hU1]
        _ = mul (star Q2) (mul (mul Sq Lam) (star U1)) := by rw [one_mul]; simp only [mul_assoc]
    have t3 : mul (neg (mul (mul (star Q2) Lam) Q2)) (mul (star Q2) (mul Sq (star U1)))
            = neg (mul (star Q2) (mul (mul Lam Sq) (star U1))) := by
      rw [neg_mul]
      apply congrArg neg
      calc mul (mul (mul (star Q2) Lam) Q2) (mul (star Q2) (mul Sq (star U1)))
          = mul (star Q2) (mul Lam (mul (mul Q2 (star Q2)) (mul Sq (star U1)))) := by simp only [mul_assoc]
        _ = mul (star Q2) (mul Lam (mul one (mul Sq (star U1)))) := by rw [hQ2_r]
        _ = mul (star Q2) (mul (mul Lam Sq) (star U1)) := by rw [one_mul]; simp only [mul_assoc]
    rw [t1, zero_mul, add_zero, t3, hComm, add_neg]
  have e32 : add (add (mul (mul (star Q2) (mul Sq (star U1))) (mul U2 Q1))
                      (mul zero zero))
                 (mul (neg (mul (mul (star Q2) Lam) Q2)) zero) = zero := by
    have t1 : mul (mul (star Q2) (mul Sq (star U1))) (mul U2 Q1) = zero := by
      calc mul (mul (star Q2) (mul Sq (star U1))) (mul U2 Q1)
          = mul (star Q2) (mul Sq (mul (mul (star U1) U2) Q1)) := by simp only [mul_assoc]
        _ = mul (star Q2) (mul Sq (mul zero Q1)) := by rw [hU12]
        _ = zero := by rw [zero_mul, mul_zero, mul_zero]
    rw [t1, zero_mul, mul_zero, zero_add, zero_add]
  have e33 : add (add (mul (mul (star Q2) (mul Sq (star U1))) (mul (mul U1 Sq) Q2))
                      (mul zero zero))
                 (mul (neg (mul (mul (star Q2) Lam) Q2)) (neg (mul (mul (star Q2) Lam) Q2))) = one := by
    have t1 : mul (mul (star Q2) (mul Sq (star U1))) (mul (mul U1 Sq) Q2)
            = mul (mul (star Q2) (mul Sq Sq)) Q2 := by
      calc mul (mul (star Q2) (mul Sq (star U1))) (mul (mul U1 Sq) Q2)
          = mul (star Q2) (mul Sq (mul (mul (star U1) U1) (mul Sq Q2))) := by simp only [mul_assoc]
        _ = mul (star Q2) (mul Sq (mul one (mul Sq Q2))) := by rw [hU1]
        _ = mul (mul (star Q2) (mul Sq Sq)) Q2 := by rw [one_mul]; simp only [mul_assoc]
    have t3 : mul (neg (mul (mul (star Q2) Lam) Q2)) (neg (mul (mul (star Q2) Lam) Q2))
            = mul (mul (star Q2) (mul Lam Lam)) Q2 := by
      rw [neg_mul_neg]
      calc mul (mul (mul (star Q2) Lam) Q2) (mul (mul (star Q2) Lam) Q2)
          = mul (star Q2) (mul Lam (mul (mul Q2 (star Q2)) (mul Lam Q2))) := by simp only [mul_assoc]
        _ = mul (star Q2) (mul Lam (mul one (mul Lam Q2))) := by rw [hQ2_r]
        _ = mul (mul (star Q2) (mul Lam Lam)) Q2 := by rw [one_mul]; simp only [mul_assoc]
    rw [t1, zero_mul, add_zero, t3]
    calc add (mul (mul (star Q2) (mul Sq Sq)) Q2) (mul (mul (star Q2) (mul Lam Lam)) Q2)
        = mul (mul (star Q2) (add (mul Lam Lam) (mul Sq Sq))) Q2 := by
            rw [add_comm, ← right_distrib, ← left_distrib]
      _ = mul (mul (star Q2) one) Q2 := by rw [hPyth]
      _ = mul (star Q2) Q2 := by rw [mul_one]
      _ = one := hQ2_l
  rw [e11, e12, e13, e21, e22, e23, e31, e32, e33]

-- ============================================================================
-- PART III. Universal Nullity Rank-Obstruction Theorem (Over Any StarRing)
-- ============================================================================

/-- Theorem 1(a) (Universal Block Nullity Obstruction):
    If Y = [[A, B], [C1, 0]] satisfies Y Y^* = I, then C1 C1^* = I and A C1^* = 0. -/
theorem nullity_block_orthogonality (A B C1 : R)
    (h12 : add (mul A (star C1)) (mul B (star zero)) = zero)
    (h22 : add (mul C1 (star C1)) (mul zero (star zero)) = one) :
    mul A (star C1) = zero ∧ mul C1 (star C1) = one := by
  rw [star_zero, mul_zero, add_zero] at h12 h22
  exact ⟨h12, h22⟩

/-- Injectivity of C1^* directly from C1 C1^* = 1 (left-invertibility). -/
theorem right_unitary_star_injective {C1 x : R}
    (hC1 : mul C1 (star C1) = one) (hx : mul (star C1) x = zero) : x = zero := by
  calc x = mul one x := (one_mul x).symm
    _ = mul (mul C1 (star C1)) x := by rw [hC1]
    _ = mul C1 (mul (star C1) x) := by rw [mul_assoc]
    _ = mul C1 zero := by rw [hx]
    _ = zero := mul_zero C1

end Block3

-- ============================================================================
-- PART IV. Universal Full-Indecomposability Zero-Submatrix Theorem (All m1,m2,r,k)
--          (Zero Classical.choice: purely constructive over decidable Fin predicates!)
-- ============================================================================

/-- Cardinality of a boolean predicate on Fin n (pure Init). -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
                countFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Constructive decidability of existential over Fin n (zero Classical.choice). -/
def existsFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ || existsFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem existsFin_eq_true : ∀ (n : Nat) (f : Fin n → Bool),
    existsFin n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, f => by
    unfold existsFin
    constructor
    · intro h
      cases hlast : f ⟨n, Nat.lt_succ_self n⟩
      · rw [hlast] at h
        have ih := (existsFin_eq_true n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).mp h
        rcases ih with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · intro ⟨i, hi⟩
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with
      | inl hlt =>
        have ih := (existsFin_eq_true n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).mpr
          ⟨⟨i.val, hlt⟩, hi⟩
        rw [ih, Bool.or_true]
      | inr heq =>
        have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
        rw [hfin] at hi
        rw [hi, Bool.true_or]

theorem countFin_le_of_imp : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = true → g i = true) → countFin n f ≤ countFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    unfold countFin
    have ih := countFin_le_of_imp n
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    have hlast : (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) ≤
                 (if g ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := by
      cases hf : f ⟨n, Nat.lt_succ_self n⟩
      · simp
      · rw [h ⟨n, Nat.lt_succ_self n⟩ hf]; simp
    exact Nat.add_le_add hlast ih

theorem countFin_range_le : ∀ (n a b : Nat),
    a ≤ b → b ≤ n →
    countFin n (fun i => decide (a ≤ i.val ∧ i.val < b)) = b - a := by
  intro n
  induction n with
  | zero =>
    intro a b hab hbn
    have ha : a = 0 := Nat.le_zero.mp (Nat.le_trans hab hbn)
    have hb : b = 0 := Nat.le_zero.mp hbn
    subst ha; subst hb; rfl
  | succ n ih =>
    intro a b hab hbn
    unfold countFin
    dsimp only
    if hlt : b ≤ n then
      have hf : decide (a ≤ n ∧ n < b) = false := by simp [Nat.not_lt.mpr hlt]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih a b hab hlt
    else
      have hb : b = n + 1 := Nat.le_antisymm hbn (Nat.succ_le_of_lt (Nat.lt_of_not_le hlt))
      subst hb
      if han : a ≤ n then
        have ht : decide (a ≤ n ∧ n < n + 1) = true := by simp [han]
        simp only [ht, ↓reduceIte]
        have hstep : countFin n (fun i => decide (a ≤ i.val ∧ i.val < n + 1)) =
                     countFin n (fun i => decide (a ≤ i.val ∧ i.val < n)) := by
          have h1 := countFin_le_of_imp n
            (fun i => decide (a ≤ i.val ∧ i.val < n + 1))
            (fun i => decide (a ≤ i.val ∧ i.val < n))
            (fun i hi => by simp only [decide_eq_true_eq] at hi ⊢; exact ⟨hi.1, i.isLt⟩)
          have h2 := countFin_le_of_imp n
            (fun i => decide (a ≤ i.val ∧ i.val < n))
            (fun i => decide (a ≤ i.val ∧ i.val < n + 1))
            (fun i hi => by simp only [decide_eq_true_eq] at hi ⊢; exact ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩)
          exact Nat.le_antisymm h1 h2
        rw [hstep, ih a n han (Nat.le_refl n)]
        omega
      else
        have ha : a = n + 1 := Nat.le_antisymm hab (Nat.succ_le_of_lt (Nat.lt_of_not_le han))
        subst ha
        have hf : decide (n + 1 ≤ n ∧ n < n + 1) = false := by
          simp [Nat.not_le.mpr (Nat.lt_succ_self n)]
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hzero : countFin n (fun i => decide (n + 1 ≤ i.val ∧ i.val < n + 1)) = 0 := by
          have hle := countFin_le_of_imp n
            (fun i => decide (n + 1 ≤ i.val ∧ i.val < n + 1))
            (fun i => decide (n ≤ i.val ∧ i.val < n))
            (fun i hi => by simp only [decide_eq_true_eq] at hi; omega)
          rw [ih n n (Nat.le_refl n) (Nat.le_refl n)] at hle
          omega
        rw [hzero]
        omega

theorem countFin_lt_of_witness : ∀ (n : Nat) (f g : Fin n → Bool) (w : Fin n),
    (∀ i, f i = true → g i = true) → g w = true → f w = false →
    countFin n f + 1 ≤ countFin n g
  | 0, _, _, w, _, _, _ => Fin.elim0 w
  | n + 1, f, g, w, h, hgw, hfw => by
    unfold countFin
    if hwn : w.val = n then
      have hw : w = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hwn
      subst hw
      rw [hfw, hgw]
      have ih := countFin_le_of_imp n
        (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    else
      have hlt : w.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.isLt) hwn
      have ih := countFin_lt_of_witness n
        (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨w.val, hlt⟩
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
        hgw hfw
      have hlast : (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) ≤
                   (if g ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := by
        cases hf : f ⟨n, Nat.lt_succ_self n⟩
        · simp
        · rw [h ⟨n, Nat.lt_succ_self n⟩ hf]; simp
      omega

/-- The universal embedded pattern Z(P, r, k) of order n = m1 + m2 + k. -/
def ZPat {m1 m2 : Nat} (P : Fin m1 → Fin m2 → Bool) (r k : Nat)
    (i j : Fin (m1 + m2 + k)) : Bool :=
  if hi1 : i.val < m1 then
    if hj1 : j.val < m2 then P ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ else true
  else if i.val < m1 + (m2 - r) then
    decide (j.val < m2)
  else
    decide (j.val < m2 ∨ m2 + (m1 - r) ≤ j.val)

/-- Theorem 1(d) (Universal Full Indecomposability Bound — ZERO Classical.choice!):
    For ALL m1, m2 >= 2, 1 <= r < min(m1, m2), k >= 0, and ANY m1 x m2 binary
    matrix P with no all-zero row and no all-zero column, EVERY nonempty zero
    submatrix S x T of Z(P, r, k) satisfies |S| + |T| < m1 + m2 + k. -/
theorem z_pattern_fully_indecomposable_bound
    {m1 m2 r k : Nat} (P : Fin m1 → Fin m2 → Bool)
    (hr1 : 1 ≤ r) (hrm1 : r < m1) (hrm2 : r < m2)
    (hNoZeroRow : ∀ i : Fin m1, ∃ j : Fin m2, P i j = true)
    (hNoZeroCol : ∀ j : Fin m2, ∃ i : Fin m1, P i j = true)
    (S T : Fin (m1 + m2 + k) → Bool)
    (hS_ne : ∃ i, S i = true) (hT_ne : ∃ j, T j = true)
    (hZero : ∀ i j, S i = true → T j = true → ZPat P r k i j = false) :
    countFin (m1 + m2 + k) S + countFin (m1 + m2 + k) T < m1 + m2 + k := by
  let n := m1 + m2 + k
  change countFin n S + countFin n T < n
  -- Decidable check: does S meet R3 (i.val >= m1 + (m2 - r))?
  cases hSR3_b : existsFin n (fun i => S i && decide (m1 + (m2 - r) ≤ i.val))
  · -- S does NOT meet R3
    have hS_noR3 : ∀ i : Fin n, S i = true → i.val < m1 + (m2 - r) := by
      intro i hSi
      cases Nat.lt_or_ge i.val (m1 + (m2 - r)) with
      | inl hlt => exact hlt
      | inr hge =>
        have hex : existsFin n (fun i => S i && decide (m1 + (m2 - r) ≤ i.val)) = true :=
          (existsFin_eq_true n _).mpr ⟨i, by simp [hSi, hge]⟩
        rw [hex] at hSR3_b
        exact Bool.noConfusion hSR3_b
    -- Decidable check: does T meet C2 U C3 (m2 <= j.val)?
    cases hTC23_b : existsFin n (fun j => T j && decide (m2 ≤ j.val))
    · -- Case 3: T lies strictly inside C1 (j.val < m2)
      have hT_lt : ∀ j : Fin n, T j = true → j.val < m2 := by
        intro j hTj
        cases Nat.lt_or_ge j.val m2 with
        | inl hlt => exact hlt
        | inr hge =>
          have hex : existsFin n (fun j => T j && decide (m2 ≤ j.val)) = true :=
            (existsFin_eq_true n _).mpr ⟨j, by simp [hTj, hge]⟩
          rw [hex] at hTC23_b
          exact Bool.noConfusion hTC23_b
      have hT_C1 : ∀ j : Fin n, T j = true → decide (0 ≤ j.val ∧ j.val < m2) = true :=
        fun j hTj => by simp [hT_lt j hTj]
      rcases hT_ne with ⟨j0, hTj0⟩
      have hj0_lt : j0.val < m2 := hT_lt j0 hTj0
      have hS_lt : ∀ i : Fin n, S i = true → i.val < m1 := by
        intro i hSi
        cases Nat.lt_or_ge i.val m1 with
        | inl hlt => exact hlt
        | inr hge =>
          have hi_lt : i.val < m1 + (m2 - r) := hS_noR3 i hSi
          have hz := hZero i j0 hSi hTj0
          unfold ZPat at hz
          have hnoti1 : ¬ i.val < m1 := Nat.not_lt.mpr hge
          simp only [hnoti1, hi_lt, ↓reduceDIte, hj0_lt, decide_true] at hz
          exact Bool.noConfusion hz
      have hS_R1 : ∀ i : Fin n, S i = true → decide (0 ≤ i.val ∧ i.val < m1) = true :=
        fun i hSi => by simp [hS_lt i hSi]
      rcases hS_ne with ⟨i0, hSi0⟩
      have hi0_lt : i0.val < m1 := hS_lt i0 hSi0
      rcases hNoZeroRow ⟨i0.val, hi0_lt⟩ with ⟨j1, hPj1⟩
      let j1_fin : Fin n := ⟨j1.val, by omega⟩
      have hTj1_false : T j1_fin = false := by
        cases hT : T j1_fin
        · rfl
        · have hz := hZero i0 j1_fin hSi0 hT
          unfold ZPat at hz
          have hj1lt : j1_fin.val < m2 := j1.isLt
          simp only [hi0_lt, hj1lt, ↓reduceDIte] at hz
          have hjeq : (⟨j1_fin.val, hj1lt⟩ : Fin m2) = j1 := Fin.ext rfl
          rw [hjeq, hPj1] at hz
          exact Bool.noConfusion hz
      rcases hNoZeroCol ⟨j0.val, hj0_lt⟩ with ⟨i1, hPi1⟩
      let i1_fin : Fin n := ⟨i1.val, by omega⟩
      have hSi1_false : S i1_fin = false := by
        cases hS : S i1_fin
        · rfl
        · have hz := hZero i1_fin j0 hS hTj0
          unfold ZPat at hz
          have hi1lt : i1_fin.val < m1 := i1.isLt
          simp only [hi1lt, hj0_lt, ↓reduceDIte] at hz
          have hieq : (⟨i1_fin.val, hi1lt⟩ : Fin m1) = i1 := Fin.ext rfl
          rw [hieq, hPi1] at hz
          exact Bool.noConfusion hz
      have hcS := countFin_lt_of_witness n S (fun i => decide (0 ≤ i.val ∧ i.val < m1)) i1_fin
        hS_R1 (by simp [i1_fin, i1.isLt]) hSi1_false
      have hcT := countFin_lt_of_witness n T (fun j => decide (0 ≤ j.val ∧ j.val < m2)) j1_fin
        hT_C1 (by simp [j1_fin, j1.isLt]) hTj1_false
      rw [countFin_range_le n 0 m1 (Nat.zero_le m1) (by omega)] at hcS
      rw [countFin_range_le n 0 m2 (Nat.zero_le m2) (by omega)] at hcT
      omega
    · -- Case 2: T meets C2 U C3
      rcases (existsFin_eq_true n _).mp hTC23_b with ⟨j23, hj23_both⟩
      have hTj23 : T j23 = true := (Bool.and_eq_true _ _).mp hj23_both |>.1
      have hj23 : m2 ≤ j23.val := of_decide_eq_true ((Bool.and_eq_true _ _).mp hj23_both |>.2)
      have hS_R2 : ∀ i : Fin n, S i = true → decide (m1 ≤ i.val ∧ i.val < m1 + (m2 - r)) = true := by
        intro i hSi
        have hi_lt : i.val < m1 + (m2 - r) := hS_noR3 i hSi
        cases Nat.lt_or_ge i.val m1 with
        | inl hi1 =>
          have hz := hZero i j23 hSi hTj23
          unfold ZPat at hz
          have hnotj : ¬ j23.val < m2 := Nat.not_lt.mpr hj23
          simp only [hi1, hnotj, ↓reduceDIte] at hz
          exact Bool.noConfusion hz
        | inr hge => simp [hge, hi_lt]
      rcases hS_ne with ⟨i0, hSi0⟩
      have hi0_R2 := of_decide_eq_true (hS_R2 i0 hSi0)
      have hT_C23 : ∀ j : Fin n, T j = true → decide (m2 ≤ j.val ∧ j.val < n) = true := by
        intro j hTj
        cases Nat.lt_or_ge j.val m2 with
        | inl hj1 =>
          have hz := hZero i0 j hSi0 hTj
          unfold ZPat at hz
          have hnoti1 : ¬ i0.val < m1 := Nat.not_lt.mpr hi0_R2.1
          simp only [hnoti1, hi0_R2.2, ↓reduceDIte, hj1, decide_true] at hz
          exact Bool.noConfusion hz
        | inr hge => simp [hge, j.isLt]
      have hcS := countFin_le_of_imp n S (fun i => decide (m1 ≤ i.val ∧ i.val < m1 + (m2 - r))) hS_R2
      have hcT := countFin_le_of_imp n T (fun j => decide (m2 ≤ j.val ∧ j.val < n)) hT_C23
      rw [countFin_range_le n m1 (m1 + (m2 - r)) (by omega) (by omega)] at hcS
      rw [countFin_range_le n m2 n (by omega) (Nat.le_refl n)] at hcT
      omega
  · -- Case 1: S meets R3
    rcases (existsFin_eq_true n _).mp hSR3_b with ⟨i3, hi3_both⟩
    have hSi3 : S i3 = true := (Bool.and_eq_true _ _).mp hi3_both |>.1
    have hi3 : m1 + (m2 - r) ≤ i3.val := of_decide_eq_true ((Bool.and_eq_true _ _).mp hi3_both |>.2)
    have hT_C2 : ∀ j : Fin n, T j = true → decide (m2 ≤ j.val ∧ j.val < m2 + (m1 - r)) = true := by
      intro j hTj
      have hz := hZero i3 j hSi3 hTj
      unfold ZPat at hz
      have h1 : ¬ i3.val < m1 := by omega
      have h2 : ¬ i3.val < m1 + (m2 - r) := Nat.not_lt.mpr hi3
      simp only [h1, h2, ↓reduceDIte] at hz
      have hz' : ¬ (j.val < m2 ∨ m2 + (m1 - r) ≤ j.val) := by
        intro hdisj
        have htrue : decide (j.val < m2 ∨ m2 + (m1 - r) ≤ j.val) = true := decide_eq_true hdisj
        rw [htrue] at hz
        exact Bool.noConfusion hz
      have hge1 : m2 ≤ j.val := Nat.le_of_not_lt (fun h => hz' (Or.inl h))
      have hlt2 : j.val < m2 + (m1 - r) := Nat.lt_of_not_le (fun h => hz' (Or.inr h))
      simp [hge1, hlt2]
    rcases hT_ne with ⟨j0, hTj0⟩
    have hj0_C2 := of_decide_eq_true (hT_C2 j0 hTj0)
    have hS_R23 : ∀ i : Fin n, S i = true → decide (m1 ≤ i.val ∧ i.val < n) = true := by
      intro i hSi
      cases Nat.lt_or_ge i.val m1 with
      | inl hi1 =>
        have hz := hZero i j0 hSi hTj0
        unfold ZPat at hz
        have hnotj : ¬ j0.val < m2 := Nat.not_lt.mpr hj0_C2.1
        simp only [hi1, hnotj, ↓reduceDIte] at hz
        exact Bool.noConfusion hz
      | inr hge => simp [hge, i.isLt]
    have hcS := countFin_le_of_imp n S (fun i => decide (m1 ≤ i.val ∧ i.val < n)) hS_R23
    have hcT := countFin_le_of_imp n T (fun j => decide (m2 ≤ j.val ∧ j.val < m2 + (m1 - r))) hT_C2
    rw [countFin_range_le n m1 n (by omega) (Nat.le_refl n)] at hcS
    rw [countFin_range_le n m2 (m2 + (m1 - r)) (by omega) (by omega)] at hcT
    omega

-- ============================================================================
-- PART V. Algebraic Field Obstructions: MacLane 8_3 (Ordered Fields / R) & Perles (9,9) 28-incidence (Q)
-- ============================================================================

class CommField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

class OrderedCommField (K : Type u) extends CommField K where
  le : K → K → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  zero_le_sq : ∀ a, le zero (mul a a)
  zero_le_one : le zero one
  not_le_zero_of_pos : ∀ a, le one a → a ≠ zero

namespace CommField

variable {K : Type u} [CommField K]

def sub (a b : K) : K := add a (neg b)
def sq (a : K) : K := mul a a
def two : K := add one one
def three : K := add two one
def four : K := add two two

theorem add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : K) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by rw [← left_distrib, zero_add]
  have h2 := congrArg (fun x => add x (neg (mul a zero))) h
  rw [add_assoc, add_neg, add_zero] at h2
  exact h2
theorem zero_mul (a : K) : mul zero a = zero := by rw [mul_comm, mul_zero]
theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul a b) (mul (neg a) b) = zero := by rw [← right_distrib, add_neg, zero_mul]
  have h2 := congrArg (fun x => add (neg (mul a b)) x) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2
theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg (a : K) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = zero := add_neg (neg a)
  have h2 := congrArg (fun x => add a x) h
  rw [← add_assoc, add_neg, zero_add, add_zero] at h2
  exact h2
theorem neg_zero : neg (zero : K) = zero := by
  have h := neg_add (zero : K)
  rw [add_zero] at h
  exact h
theorem neg_add_dist (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (add (neg a) (neg b)) = zero := by
    calc add (add a b) (add (neg a) (neg b))
        = add (add a (neg a)) (add b (neg b)) := by
            rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
                add_assoc (neg a) b (neg b), ← add_assoc a (neg a)]
      _ = add zero zero := by rw [add_neg, add_neg]
      _ = zero := zero_add zero
  have h2 := congrArg (fun x => add (neg (add a b)) x) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2.symm
theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = zero) : a = b := by
  have h2 := congrArg (fun x => add x b) h
  unfold sub at h2
  rw [add_assoc, neg_add, add_zero, zero_add] at h2
  exact h2
theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : a = neg b := by
  have h2 := congrArg (fun x => add x (neg b)) h
  rw [add_assoc, add_neg, add_zero, zero_add] at h2
  exact h2
theorem mul_eq_zero_right {a b : K} (h : mul a b = zero) (ha : a ≠ zero) : b = zero := by
  have h2 := congrArg (fun x => mul (inv a) x) h
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv a ha, one_mul, mul_zero] at h2
  exact h2
theorem neg_eq_zero_of_eq_zero {a : K} (h : neg a = zero) : a = zero := by
  have h2 := congrArg neg h
  rw [neg_neg, neg_zero] at h2
  exact h2

def dot3 (u v : K × K × K) : K :=
  add (add (mul u.1 v.1) (mul u.2.1 v.2.1)) (mul u.2.2 v.2.2)

def det3 (u v w : K × K × K) : K :=
  add (add (mul u.1 (sub (mul v.2.1 w.2.2) (mul v.2.2 w.2.1)))
           (neg (mul u.2.1 (sub (mul v.1 w.2.2) (mul v.2.2 w.1)))))
      (mul u.2.2 (sub (mul v.1 w.2.1) (mul v.2.1 w.1)))

theorem mul_det3_eq_zero_slot1 (u v w n : K × K × K)
    (hu : dot3 u n = zero) (hv : dot3 v n = zero) (hw : dot3 w n = zero) :
    mul n.1 (det3 u v w) = zero := by
  have hu1 : mul u.1 n.1 = neg (add (mul u.2.1 n.2.1) (mul u.2.2 n.2.2)) := by
    unfold dot3 at hu; rw [add_assoc] at hu; exact neg_eq_of_add_eq_zero hu
  have hv1 : mul v.1 n.1 = neg (add (mul v.2.1 n.2.1) (mul v.2.2 n.2.2)) := by
    unfold dot3 at hv; rw [add_assoc] at hv; exact neg_eq_of_add_eq_zero hv
  have hw1 : mul w.1 n.1 = neg (add (mul w.2.1 n.2.1) (mul w.2.2 n.2.2)) := by
    unfold dot3 at hw; rw [add_assoc] at hw; exact neg_eq_of_add_eq_zero hw
  let a1 := u.2.1; let a2 := u.2.2
  let b1 := v.2.1; let b2 := v.2.2
  let c1 := w.2.1; let c2 := w.2.2
  let y := n.2.1; let z := n.2.2
  have hdet_scale : mul n.1 (det3 u v w) =
      add (add (mul (mul u.1 n.1) (sub (mul b1 c2) (mul b2 c1)))
               (neg (mul a1 (sub (mul (mul v.1 n.1) c2) (mul b2 (mul w.1 n.1))))))
          (mul a2 (sub (mul (mul v.1 n.1) c1) (mul b1 (mul w.1 n.1)))) := by
    unfold det3 sub
    simp only [left_distrib, mul_neg]
    have s1 : mul n.1 (mul u.1 (mul b1 c2)) = mul (mul u.1 n.1) (mul b1 c2) := by
      rw [← mul_assoc, mul_comm n.1 u.1]
    have s2 : mul n.1 (mul u.1 (mul b2 c1)) = mul (mul u.1 n.1) (mul b2 c1) := by
      rw [← mul_assoc, mul_comm n.1 u.1]
    have s3 : mul n.1 (mul a1 (mul v.1 c2)) = mul a1 (mul (mul v.1 n.1) c2) := by
      rw [← mul_assoc, mul_comm n.1 a1, mul_assoc a1 n.1, ← mul_assoc n.1 v.1, mul_comm n.1 v.1]
    have s4 : mul n.1 (mul a1 (mul b2 w.1)) = mul a1 (mul b2 (mul w.1 n.1)) := by
      rw [← mul_assoc, mul_comm n.1 a1, mul_assoc a1 n.1, ← mul_assoc n.1 b2, mul_comm n.1 b2,
          mul_assoc b2 n.1 w.1, mul_comm n.1 w.1]
    have s5 : mul n.1 (mul a2 (mul v.1 c1)) = mul a2 (mul (mul v.1 n.1) c1) := by
      rw [← mul_assoc, mul_comm n.1 a2, mul_assoc a2 n.1, ← mul_assoc n.1 v.1, mul_comm n.1 v.1]
    have s6 : mul n.1 (mul a2 (mul b1 w.1)) = mul a2 (mul b1 (mul w.1 n.1)) := by
      rw [← mul_assoc, mul_comm n.1 a2, mul_assoc a2 n.1, ← mul_assoc n.1 b1, mul_comm n.1 b1,
          mul_assoc b1 n.1 w.1, mul_comm n.1 w.1]
    rw [s1, s2, s3, s4, s5, s6]
  rw [hdet_scale, hu1, hv1, hw1]
  have h_lin : ∀ (p1 p2 p3 q1 q2 q3 : K),
      add (add (mul (neg (add p1 q1)) (sub (mul b1 c2) (mul b2 c1)))
               (neg (mul a1 (sub (mul (neg (add p2 q2)) c2) (mul b2 (neg (add p3 q3)))))))
          (mul a2 (sub (mul (neg (add p2 q2)) c1) (mul b1 (neg (add p3 q3)))))
      = neg (add (add (add (mul p1 (sub (mul b1 c2) (mul b2 c1)))
                           (neg (mul a1 (sub (mul p2 c2) (mul b2 p3)))))
                      (mul a2 (sub (mul p2 c1) (mul b1 p3))))
                 (add (add (mul q1 (sub (mul b1 c2) (mul b2 c1)))
                           (neg (mul a1 (sub (mul q2 c2) (mul b2 q3)))))
                      (mul a2 (sub (mul q2 c1) (mul b1 q3))))) := by
    intro p1 p2 p3 q1 q2 q3
    have split3 : ∀ (u1 u2 u3 v1 v2 v3 : K),
        add (add (add u1 v1) (add u2 v2)) (add u3 v3) =
        add (add (add u1 u2) u3) (add (add v1 v2) v3) := by
      intro u1 u2 u3 v1 v2 v3
      have hA : add (add u1 v1) (add u2 v2) = add (add u1 u2) (add v1 v2) := by
        rw [add_assoc, ← add_assoc v1 u2 v2, add_comm v1 u2, add_assoc u2 v1 v2, ← add_assoc]
      rw [hA, add_assoc, ← add_assoc (add v1 v2) u3 v3, add_comm (add v1 v2) u3,
          add_assoc u3 (add v1 v2) v3, ← add_assoc]
    have t1 : mul (neg (add p1 q1)) (sub (mul b1 c2) (mul b2 c1))
            = add (neg (mul p1 (sub (mul b1 c2) (mul b2 c1))))
                  (neg (mul q1 (sub (mul b1 c2) (mul b2 c1)))) := by
      rw [neg_mul, right_distrib, neg_add_dist]
    have t2 : neg (mul a1 (sub (mul (neg (add p2 q2)) c2) (mul b2 (neg (add p3 q3)))))
            = add (neg (neg (mul a1 (sub (mul p2 c2) (mul b2 p3)))))
                  (neg (neg (mul a1 (sub (mul q2 c2) (mul b2 q3))))) := by
      unfold sub
      simp only [neg_mul, mul_neg, neg_neg, right_distrib, left_distrib, neg_add_dist]
      rw [add_assoc, ← add_assoc (mul a1 (mul q2 c2)) (neg (mul a1 (mul b2 p3))),
          add_comm (mul a1 (mul q2 c2)) (neg (mul a1 (mul b2 p3))),
          add_assoc (neg (mul a1 (mul b2 p3))), ← add_assoc]
    have t3 : mul a2 (sub (mul (neg (add p2 q2)) c1) (mul b1 (neg (add p3 q3))))
            = add (neg (mul a2 (sub (mul p2 c1) (mul b1 p3))))
                  (neg (mul a2 (sub (mul q2 c1) (mul b1 q3)))) := by
      unfold sub
      simp only [neg_mul, mul_neg, neg_neg, right_distrib, left_distrib, neg_add_dist]
      rw [add_assoc, ← add_assoc (neg (mul a2 (mul q2 c1))) (mul a2 (mul b1 p3)),
          add_comm (neg (mul a2 (mul q2 c1))) (mul a2 (mul b1 p3)),
          add_assoc (mul a2 (mul b1 p3)), ← add_assoc]
    rw [t1, t2, t3, split3]
    simp only [← neg_add_dist]
  rw [h_lin]
  have h_y : add (add (mul (mul a1 y) (sub (mul b1 c2) (mul b2 c1)))
                      (neg (mul a1 (sub (mul (mul b1 y) c2) (mul b2 (mul c1 y))))))
                 (mul a2 (sub (mul (mul b1 y) c1) (mul b1 (mul c1 y)))) = zero := by
    have t12 : mul (mul a1 y) (sub (mul b1 c2) (mul b2 c1)) =
               mul a1 (sub (mul (mul b1 y) c2) (mul b2 (mul c1 y))) := by
      unfold sub
      simp only [left_distrib, mul_neg, mul_assoc]
      have s1 : mul a1 (mul y (mul b1 c2)) = mul a1 (mul b1 (mul y c2)) := by
        rw [← mul_assoc y b1 c2, mul_comm y b1, mul_assoc b1 y c2]
      have s2 : mul a1 (mul y (mul b2 c1)) = mul a1 (mul b2 (mul c1 y)) := by
        rw [← mul_assoc y b2 c1, mul_comm y b2, mul_assoc b2 y c1, mul_comm y c1]
      rw [s1, s2]
    have t3 : sub (mul (mul b1 y) c1) (mul b1 (mul c1 y)) = zero := by
      unfold sub
      have s3 : mul (mul b1 y) c1 = mul b1 (mul c1 y) := by rw [mul_assoc b1 y c1, mul_comm y c1]
      rw [s3, add_neg]
    rw [t12, add_neg, t3, mul_zero, zero_add]
  have h_z : add (add (mul (mul a2 z) (sub (mul b1 c2) (mul b2 c1)))
                      (neg (mul a1 (sub (mul (mul b2 z) c2) (mul b2 (mul c2 z))))))
                 (mul a2 (sub (mul (mul b2 z) c1) (mul b1 (mul c2 z)))) = zero := by
    have t2 : sub (mul (mul b2 z) c2) (mul b2 (mul c2 z)) = zero := by
      unfold sub
      have s2 : mul (mul b2 z) c2 = mul b2 (mul c2 z) := by rw [mul_assoc b2 z c2, mul_comm z c2]
      rw [s2, add_neg]
    have t13 : mul (mul a2 z) (sub (mul b1 c2) (mul b2 c1)) =
               neg (mul a2 (sub (mul (mul b2 z) c1) (mul b1 (mul c2 z)))) := by
      unfold sub
      simp only [left_distrib, mul_neg, neg_add_dist, neg_neg, mul_assoc]
      have s1 : mul a2 (mul z (mul b1 c2)) = mul a2 (mul b1 (mul c2 z)) := by
        rw [← mul_assoc z b1 c2, mul_comm z b1, mul_assoc b1 z c2, mul_comm z c2]
      have s3 : mul a2 (mul z (mul b2 c1)) = mul a2 (mul b2 (mul z c1)) := by
        rw [← mul_assoc z b2 c1, mul_comm z b2, mul_assoc b2 z c1]
      rw [s1, s3, add_comm]
    rw [t2, mul_zero, neg_zero, add_zero, t13, neg_add]
  rw [h_y, h_z, zero_add, neg_zero]

theorem det3_cyc (x y z : K × K × K) :
    det3 (x.2.1, x.2.2, x.1) (y.2.1, y.2.2, y.1) (z.2.1, z.2.2, z.1) = det3 x y z := by
  rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; rcases z with ⟨z1, z2, z3⟩
  unfold det3 sub
  simp only [left_distrib, mul_neg, neg_add_dist, neg_neg]
  have rot3 : ∀ (A B C : K), add (add B C) A = add (add A B) C := by
    intro A B C; rw [add_comm (add B C) A, add_assoc]
  have b1 : add (mul x2 (mul y3 z1)) (neg (mul x2 (mul y1 z3))) =
            add (neg (mul x2 (mul y1 z3))) (mul x2 (mul y3 z1)) := add_comm _ _
  have b2 : add (neg (mul x3 (mul y2 z1))) (mul x3 (mul y1 z2)) =
            add (mul x3 (mul y1 z2)) (neg (mul x3 (mul y2 z1))) := add_comm _ _
  rw [b1, b2, rot3]

theorem dot3_cyc (x m : K × K × K) :
    dot3 (x.2.1, x.2.2, x.1) (m.2.1, m.2.2, m.1) = dot3 x m := by
  rcases x with ⟨x1, x2, x3⟩; rcases m with ⟨m1, m2, m3⟩
  unfold dot3
  rw [add_comm (add (mul x2 m2) (mul x3 m3)) (mul x1 m1), add_assoc]

theorem det3_eq_zero_of_orth_nonzero (u v w n : K × K × K)
    (hn : n.1 ≠ zero ∨ n.2.1 ≠ zero ∨ n.2.2 ≠ zero)
    (hu : dot3 u n = zero) (hv : dot3 v n = zero) (hw : dot3 w n = zero) :
    det3 u v w = zero := by
  rcases hn with h1 | h2 | h3
  · exact mul_eq_zero_right (mul_det3_eq_zero_slot1 u v w n hu hv hw) h1
  · have h := mul_det3_eq_zero_slot1
      (u.2.1, u.2.2, u.1) (v.2.1, v.2.2, v.1) (w.2.1, w.2.2, w.1) (n.2.1, n.2.2, n.1)
      (by rw [dot3_cyc]; exact hu) (by rw [dot3_cyc]; exact hv) (by rw [dot3_cyc]; exact hw)
    rw [det3_cyc] at h
    exact mul_eq_zero_right h h2
  · have h := mul_det3_eq_zero_slot1
      (u.2.2, u.1, u.2.1) (v.2.2, v.1, v.2.1) (w.2.2, w.1, w.2.1) (n.2.2, n.1, n.2.1)
      (by rw [(dot3_cyc (u.2.1, u.2.2, u.1) (n.2.1, n.2.2, n.1)).trans (dot3_cyc u n)]; exact hu)
      (by rw [(dot3_cyc (v.2.1, v.2.2, v.1) (n.2.1, n.2.2, n.1)).trans (dot3_cyc v n)]; exact hv)
      (by rw [(dot3_cyc (w.2.1, w.2.2, w.1) (n.2.1, n.2.2, n.1)).trans (dot3_cyc w n)]; exact hw)
    rw [(det3_cyc (u.2.1, u.2.2, u.1) (v.2.1, v.2.2, v.1) (w.2.1, w.2.2, w.1)).trans (det3_cyc u v w)] at h
    exact mul_eq_zero_right h h3

/-- Lemma 2.1 (MacLane 8_3 Exact Determinant Identity over ANY Field K):
    For u5 = (1, 0, 1 - t), u6 = (t, 1, t), u7 = (1, 1, 0),
    det3(u5, u6, u7) = -(t^2 - t + 1). -/
theorem maclane_det_identity (t : K) :
    det3 (one, zero, sub one t) (t, one, t) (one, one, zero) =
    neg (add (sub (sq t) t) one) := by
  unfold det3 sub sq
  simp only [one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, neg_zero]
  simp only [left_distrib, right_distrib, one_mul, mul_one, mul_neg, neg_mul, neg_add_dist, neg_neg]
  calc add (neg t) (add (add t (neg (mul t t))) (add (neg one) t))
      = add (add (neg t) t) (add (neg (mul t t)) (add (neg one) t)) := by
          rw [← add_assoc (neg t), ← add_assoc (neg t), add_assoc (add (neg t) t)]
    _ = add (neg (mul t t)) (add (neg one) t) := by rw [neg_add, zero_add]
    _ = add (add (neg (mul t t)) t) (neg one) := by
          rw [add_comm (neg one) t, ← add_assoc]

/-- Lemma 2.1(b) (Sum-of-Squares Identity over ANY Field K):
    4*(t^2 - t + 1) = (2t - 1)^2 + 3. -/
theorem maclane_sos_identity (t : K) :
    mul four (add (sub (sq t) t) one) = add (sq (sub (mul two t) one)) three := by
  unfold four three two sub sq
  simp only [left_distrib, right_distrib, one_mul, mul_one, mul_neg, neg_mul, neg_add_dist, neg_neg]
  have rhs_eq :
      add (add (add (add (add (mul t t) (mul t t)) (neg t))
                    (add (add (mul t t) (mul t t)) (neg t)))
               (add (add (neg t) (neg t)) one))
          (add (add one one) one)
      = add (add (add (add (mul t t) (mul t t)) (add (mul t t) (mul t t)))
                 (add (add (neg t) (neg t)) (add (neg t) (neg t))))
            (add (add one one) (add one one)) := by
    have p1 : add (add (add (mul t t) (mul t t)) (neg t))
                  (add (add (mul t t) (mul t t)) (neg t))
            = add (add (add (mul t t) (mul t t)) (add (mul t t) (mul t t)))
                  (add (neg t) (neg t)) := by
      rw [add_assoc, ← add_assoc (neg t) (add (mul t t) (mul t t)),
          add_comm (neg t) (add (mul t t) (mul t t)),
          add_assoc (add (mul t t) (mul t t)) (neg t), ← add_assoc]
    rw [p1]
    have p2 : ∀ (A B C D : K),
        add (add (add A B) (add B C)) D = add (add A (add B B)) (add C D) := by
      intro A B C D
      rw [add_assoc A B (add B C), ← add_assoc B B C, ← add_assoc A (add B B) C, add_assoc]
    rw [p2]
    have p3 : add (one : K) (add (add one one) one) = add (add one one) (add one one) := by
      rw [add_comm (one : K) (add (add one one) one), add_assoc]
    rw [p3]
  exact rhs_eq.symm

/-- Theorem 2 (MacLane 8_3 Non-Realizability over ANY Ordered Field K, incl. R):
    In any OrderedCommField K, t^2 - t + 1 != 0 for all t in K; hence if u5, u6, u7
    are orthogonal to a nonzero line vector v5, contradiction! -/
theorem maclane_impossible_over_ordered_field {K : Type u} [OrderedCommField K]
    (t : K) (v5 : K × K × K)
    (hv5 : v5.1 ≠ zero ∨ v5.2.1 ≠ zero ∨ v5.2.2 ≠ zero)
    (h5 : dot3 (one, zero, sub one t) v5 = zero)
    (h6 : dot3 (t, one, t) v5 = zero)
    (h7 : dot3 (one, one, zero) v5 = zero) : False := by
  have hdet := det3_eq_zero_of_orth_nonzero _ _ _ v5 hv5 h5 h6 h7
  rw [maclane_det_identity] at hdet
  have hpoly : add (sub (sq t) t) one = zero := neg_eq_zero_of_eq_zero hdet
  have h4 : mul four (add (sub (sq t) t) one) = zero := by rw [hpoly, mul_zero]
  rw [maclane_sos_identity] at h4
  have hsq : OrderedCommField.le (zero : K) (sq (sub (mul two t) one)) :=
    OrderedCommField.zero_le_sq _
  have h01 : OrderedCommField.le (zero : K) one := OrderedCommField.zero_le_one
  have h12 : OrderedCommField.le (one : K) two := by
    have h := OrderedCommField.add_le_add (one : K) one zero one (OrderedCommField.le_refl one) h01
    rw [add_zero] at h
    exact h
  have h13 : OrderedCommField.le (one : K) three := by
    have h := OrderedCommField.add_le_add (one : K) two zero one h12 h01
    rw [add_zero] at h
    exact h
  have h1_rhs : OrderedCommField.le (one : K) (add (sq (sub (mul two t) one)) three) := by
    have h := OrderedCommField.add_le_add (zero : K) (sq (sub (mul two t) one)) one three hsq h13
    rw [zero_add] at h
    exact h
  exact OrderedCommField.not_le_zero_of_pos _ h1_rhs h4

-- ============================================================================
-- PART VI. Perles (9,9) 28-incidence Exact Determinant Obstruction & Non-Realizability over Q
-- ============================================================================

/-- Lemma 3.1(a) (Perles (9,9) 28-incidence First Collinearity Determinant over ANY Field K):
    For p2 = (a, 1, 1), p3 = (1, b, 1), p5 = (1, -1, 0), det3(p2, p3, p5) = a - b. -/
theorem perles_det1_identity (a b : K) :
    det3 (a, one, one) (one, b, one) (one, neg one, zero) = sub a b := by
  unfold det3 sub
  simp only [one_mul, mul_one, mul_zero, zero_add, mul_neg, neg_neg]
  rw [add_assoc a one (add (neg one) (neg b)), ← add_assoc one (neg one) (neg b), add_neg, zero_add]

/-- Lemma 3.1(b) (Perles (9,9) 28-incidence Second Collinearity Determinant over ANY Field K):
    For p3 = (1, a, 1), p4 = (0, 1, 1), p6 = (a, 1, 0), det3(p3, p4, p6) = a^2 - a - 1. -/
theorem perles_det2_identity (a : K) :
    det3 (one, a, one) (zero, one, one) (a, one, zero) = sub (sub (sq a) a) one := by
  unfold det3 sub sq
  simp only [one_mul, mul_one, mul_zero, zero_add, mul_neg, neg_neg]
  rw [add_comm (neg one) (mul a a), add_assoc (mul a a) (neg one) (neg a),
      add_comm (neg one) (neg a), ← add_assoc]

/-- Lemma 3.1 (Perles (9,9) 28-incidence Combined Obstruction over ANY Field K):
    If p2=(a,1,1), p3=(1,b,1), p5=(1,-1,0) are orthogonal to nonzero v5, and
    p3=(1,b,1), p4=(0,1,1), p6=(a,1,0) are orthogonal to nonzero v7, then
    a = b and a^2 - a - 1 = 0. -/
theorem perles_forces_golden_equation (a b : K) (v5 v7 : K × K × K)
    (hv5 : v5.1 ≠ zero ∨ v5.2.1 ≠ zero ∨ v5.2.2 ≠ zero)
    (hv7 : v7.1 ≠ zero ∨ v7.2.1 ≠ zero ∨ v7.2.2 ≠ zero)
    (h5_2 : dot3 (a, one, one) v5 = zero)
    (h5_3 : dot3 (one, b, one) v5 = zero)
    (h5_5 : dot3 (one, neg one, zero) v5 = zero)
    (h7_3 : dot3 (one, b, one) v7 = zero)
    (h7_4 : dot3 (zero, one, one) v7 = zero)
    (h7_6 : dot3 (a, one, zero) v7 = zero) :
    b = a ∧ sub (sub (sq a) a) one = zero := by
  have hd1 := det3_eq_zero_of_orth_nonzero _ _ _ v5 hv5 h5_2 h5_3 h5_5
  rw [perles_det1_identity] at hd1
  have hab : a = b := eq_of_sub_eq_zero hd1
  subst hab
  have hd2 := det3_eq_zero_of_orth_nonzero _ _ _ v7 hv7 h7_3 h7_4 h7_6
  rw [perles_det2_identity] at hd2
  exact ⟨rfl, hd2⟩

/-- Lemma 3.1 (Direct Projective-Frame Determinant on P_Perles[{8,7,4},{8,7,4}]=I_3):
    For u2 = (a, 0, 1), u3 = (1, b, 1), u5 = (1, 1, 0), det3(u2, u3, u5) = 1 - a - b. -/
theorem perles_frame_det_identity (a b : K) :
    det3 (a, zero, one) (one, b, one) (one, one, zero) = sub (sub one a) b := by
  unfold det3 sub
  simp only [one_mul, mul_one, mul_zero, zero_add, add_zero, neg_zero, mul_neg]
  rw [add_comm (neg a) (add one (neg b)), add_assoc one (neg b) (neg a),
      add_comm (neg b) (neg a), ← add_assoc]

/-- Lemma 3.1 (Direct Projective-Frame Elimination over ANY CommField K):
    If u3 = (1, b, 1) is orthogonal to v5 = (1, a, 0) and u2 = (a, 0, 1),
    u3 = (1, b, 1), u5 = (1, 1, 0) are orthogonal to a nonzero vector v3,
    then a^2 - a - 1 = 0. -/
theorem perles_frame_forces_golden_equation (a b : K) (v3 : K × K × K)
    (hv3 : v3.1 ≠ zero ∨ v3.2.1 ≠ zero ∨ v3.2.2 ≠ zero)
    (hu3v5 : dot3 (one, b, one) (one, a, zero) = zero)
    (hu2 : dot3 (a, zero, one) v3 = zero)
    (hu3 : dot3 (one, b, one) v3 = zero)
    (hu5 : dot3 (one, one, zero) v3 = zero) :
    sub (sub (sq a) a) one = zero := by
  have hdet := det3_eq_zero_of_orth_nonzero _ _ _ v3 hv3 hu2 hu3 hu5
  rw [perles_frame_det_identity] at hdet
  unfold dot3 at hu3v5
  simp only [one_mul, mul_zero, add_zero] at hu3v5
  have hcomb : add (mul a (sub (sub one a) b)) (add one (mul b a)) = zero := by
    rw [hdet, hu3v5, mul_zero, zero_add]
  have hid : add (mul a (sub (sub one a) b)) (add one (mul b a)) =
      neg (sub (sub (sq a) a) one) := by
    unfold sub sq
    simp only [left_distrib, mul_one, mul_neg, neg_add_dist, neg_neg]
    rw [mul_comm b a]
    have hstep : add (add (add a (neg (mul a a))) (neg (mul a b))) (add one (mul a b))
        = add (add (add a (neg (mul a a))) one) (add (neg (mul a b)) (mul a b)) := by
      rw [add_assoc (add a (neg (mul a a))),
          add_comm (neg (mul a b)) (add one (mul a b)),
          add_assoc one (mul a b) (neg (mul a b)),
          add_comm (mul a b) (neg (mul a b)),
          ← add_assoc (add a (neg (mul a a))) one]
    rw [hstep, neg_add, add_zero]
    rw [add_comm a (neg (mul a a))]
  rw [hid] at hcomb
  exact neg_eq_zero_of_eq_zero hcomb

end CommField

-- ============================================================================
-- PART VI(b). Exact Integer Parity Proof: a^2 - a - 1 = 0 Has No Root in Q
-- ============================================================================

/-- Elementary exact integer parity theorem (ZERO axioms, zero Classical.choice!):
    For all integers p, q with gcd(|p|, |q|) = 1, p^2 - p*q - q^2 != 0. -/
theorem int_no_golden_root (p q : Int) (hcop : Nat.gcd p.natAbs q.natAbs = 1) :
    p * p - p * q - q * q ≠ 0 := by
  intro heq
  have hmod : (p * p - p * q - q * q) % 2 = 0 := by rw [heq]; rfl
  have hred : ((p % 2) * (p % 2) - (p % 2) * (q % 2) - (q % 2) * (q % 2)) % 2 = 0 := by
    have h1 : (p * p - p * q - q * q) % 2 =
              ((p % 2) * (p % 2) - (p % 2) * (q % 2) - (q % 2) * (q % 2)) % 2 := by
      simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]
    rw [← h1, hmod]
  have hp_cases : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq_cases : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp_cases with hp0 | hp1 <;> rcases hq_cases with hq0 | hq1
  · have hp2 : 2 ∣ p.natAbs := by omega
    have hq2 : 2 ∣ q.natAbs := by omega
    have hg2 : 2 ∣ Nat.gcd p.natAbs q.natAbs := Nat.dvd_gcd hp2 hq2
    rw [hcop] at hg2
    omega
  · rw [hp0, hq1] at hred; exact absurd hred (by decide)
  · rw [hp1, hq0] at hred; exact absurd hred (by decide)
  · rw [hp1, hq1] at hred; exact absurd hred (by decide)

/-- Exact rational non-existence (clearing denominators with arbitrary nonzero q):
    For ALL integers p, q with q != 0, p^2 - p*q - q^2 != 0. -/
theorem int_no_golden_root_any_nonzero (p q : Int) (hq : q ≠ 0) :
    p * p - p * q - q * q ≠ 0 := by
  intro heq
  let g := Nat.gcd p.natAbs q.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs (Int.natAbs_pos.mpr hq)
  have hgp : (g : Int) ∣ p := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left p.natAbs q.natAbs)
  have hgq : (g : Int) ∣ q := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right p.natAbs q.natAbs)
  rcases hgp with ⟨p', hp'⟩
  rcases hgq with ⟨q', hq'⟩
  have hcop : Nat.gcd p'.natAbs q'.natAbs = 1 := by
    have hmul : g * Nat.gcd p'.natAbs q'.natAbs = g * 1 := by
      have hpabs : p.natAbs = g * p'.natAbs := by
        rw [hp', Int.natAbs_mul, Int.natAbs_natCast]
      have hqabs : q.natAbs = g * q'.natAbs := by
        rw [hq', Int.natAbs_mul, Int.natAbs_natCast]
      rw [← Nat.gcd_mul_left, ← hpabs, ← hqabs, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hred : p' * p' - p' * q' - q' * q' = 0 := by
    have hfac : ((g : Int) * (g : Int)) * (p' * p' - p' * q' - q' * q') = 0 := by
      have hcalc : p * p - p * q - q * q = ((g : Int) * (g : Int)) * (p' * p' - p' * q' - q' * q') := by
        rw [hp', hq']
        have h1 : (g : Int) * p' * ((g : Int) * p') = (g : Int) * (g : Int) * (p' * p') := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm p' (g : Int) p']
        have h2 : (g : Int) * p' * ((g : Int) * q') = (g : Int) * (g : Int) * (p' * q') := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm p' (g : Int) q']
        have h3 : (g : Int) * q' * ((g : Int) * q') = (g : Int) * (g : Int) * (q' * q') := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm q' (g : Int) q']
        rw [h1, h2, h3, ← Int.mul_sub, ← Int.mul_sub]
      rw [← hcalc, heq]
    have hg2 : (g : Int) * (g : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    rcases Int.mul_eq_zero.mp hfac with h0 | h0
    · exact False.elim (hg2 h0)
    · exact h0
  exact int_no_golden_root p' q' hcop hred

-- ============================================================================
-- PART VII. Concrete Zero-Axiom Kernel Certificates (MacLane & Perles Data)
-- ============================================================================

/-- Exact MacLane 8_3 symmetric zero-pattern P_ML (8 x 8). -/
def P_ML (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 0 | 0, 4 | 0, 6 => false
  | 1, 1 | 1, 3 | 1, 7 => false
  | 2, 2 | 2, 3 | 2, 4 => false
  | 3, 1 | 3, 2 | 3, 6 => false
  | 4, 0 | 4, 2 | 4, 7 => false
  | 5, 5 | 5, 6 | 5, 7 => false
  | 6, 0 | 6, 3 | 6, 5 => false
  | 7, 1 | 7, 4 | 7, 5 => false
  | _, _ => true

/-- Exact Perles (9,9) 28-incidence symmetric zero-pattern P_Perles (9 x 9). -/
def P_Perles (i j : Fin 9) : Bool :=
  match i.val, j.val with
  | 0, 0 | 0, 1 | 0, 8 => false
  | 1, 0 | 1, 2 | 1, 6 => false
  | 2, 1 | 2, 3 | 2, 7 => false
  | 3, 2 | 3, 3 | 3, 5 => false
  | 4, 5 | 4, 6 | 4, 7 | 4, 8 => false
  | 5, 3 | 5, 4 | 5, 6 => false
  | 6, 1 | 6, 4 | 6, 5 => false
  | 7, 2 | 7, 4 | 7, 8 => false
  | 8, 0 | 8, 4 | 8, 7 => false
  | _, _ => true

/-- Count zeros in an n x n boolean matrix. -/
def countZeros (n : Nat) (M : Fin n → Fin n → Bool) : Nat :=
  countFin n (fun _ => true) * n -
    (List.finRange n).foldl (fun acc i => acc + countFin n (fun j => M i j)) 0

theorem P_ML_symmetric : ∀ i j : Fin 8, P_ML i j = P_ML j i := by decide
theorem P_Perles_symmetric : ∀ i j : Fin 9, P_Perles i j = P_Perles j i := by decide

theorem P_ML_no_zero_row : ∀ i : Fin 8, ∃ j : Fin 8, P_ML i j = true := by decide
theorem P_ML_no_zero_col : ∀ j : Fin 8, ∃ i : Fin 8, P_ML i j = true := by decide
theorem P_Perles_no_zero_row : ∀ i : Fin 9, ∃ j : Fin 9, P_Perles i j = true := by decide
theorem P_Perles_no_zero_col : ∀ j : Fin 9, ∃ i : Fin 9, P_Perles i j = true := by decide

theorem P_ML_zero_count : countZeros 8 P_ML = 24 := by decide
theorem P_Perles_zero_count : countZeros 9 P_Perles = 28 := by decide
theorem Z_ML_16_zero_count : countZeros 16 (ZPat P_ML 3 0) = 79 := by decide
theorem Z_Perles_18_zero_count : countZeros 18 (ZPat P_Perles 3 0) = 100 := by decide

/-- Corollary: Every embedded MacLane pattern Z(P_ML, 3, k) for ALL k >= 0 (all n >= 16)
    has no nonempty zero submatrix with |S| + |T| >= 16 + k (fully indecomposable). -/
theorem maclane_all_n_fully_indecomposable (k : Nat)
    (S T : Fin (8 + 8 + k) → Bool)
    (hS : ∃ i, S i = true) (hT : ∃ j, T j = true)
    (hZ : ∀ i j, S i = true → T j = true → ZPat P_ML 3 k i j = false) :
    countFin (8 + 8 + k) S + countFin (8 + 8 + k) T < 8 + 8 + k :=
  z_pattern_fully_indecomposable_bound P_ML (by omega) (by omega) (by omega)
    P_ML_no_zero_row P_ML_no_zero_col S T hS hT hZ

/-- Corollary: Every embedded Perles pattern Z(P_Perles, 3, k) for ALL k >= 0 (all n >= 18)
    has no nonempty zero submatrix with |S| + |T| >= 18 + k (fully indecomposable). -/
theorem perles_all_n_fully_indecomposable (k : Nat)
    (S T : Fin (9 + 9 + k) → Bool)
    (hS : ∃ i, S i = true) (hT : ∃ j, T j = true)
    (hZ : ∀ i j, S i = true → T j = true → ZPat P_Perles 3 k i j = false) :
    countFin (9 + 9 + k) S + countFin (9 + 9 + k) T < 9 + 9 + k :=
  z_pattern_fully_indecomposable_bound P_Perles (by omega) (by omega) (by omega)
    P_Perles_no_zero_row P_Perles_no_zero_col S T hS hT hZ

/-- Exact 3x3 integer commutation certificate M_ML * G_ML = G_ML * M_ML (0 axioms). -/
def mat3Mul (A B : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def M_ML_int (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 1, 2 | 2, 1 => -2
  | _, _ => 1

def G_ML_int (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 0, 0 => 6
  | 1, 1 | 2, 2 => 5
  | 1, 2 | 2, 1 => 1
  | _, _ => 0

theorem maclane_M_G_commute : ∀ i j : Fin 3, mat3Mul M_ML_int G_ML_int i j = mat3Mul G_ML_int M_ML_int i j := by
  decide

/-- Exact Pythagorean eigenvalue certificate for Perles Y_18: (-3)^2 + 4^2 = 5^2 and 4^2 + 3^2 = 5^2. -/
theorem perles_pythagorean_identity :
    ((-3 : Int) * (-3) + 4 * 4 = 5 * 5) ∧ ((4 : Int) * 4 + 3 * 3 = 5 * 5) := by
  decide

end OrthogonalZeroPatterns
