import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Hungerford 제5장: F[x]에서의 합동관계와 합동류 산술

체 F 위의 다항식에 대한 합동관계(congruence)와 합동류(residue class)를
정리하기 위한 파일이다.
-/

namespace CKKSLean4.Hungerford.Chapter05

/-!
## 5.1 F[x]에서의 합동과 합동류

### 정의: 모듈로 p(x) 합동

교재 5.1절에서 F는 체이고 p ∈ F[x]는 0이 아니다. f - g가 p로
나누어지면 f와 g가 모듈로 p 합동(congruent)이라고 한다. 즉,
`p ∣ f - g`이며, 이는 어떤 다항식 k에 대해 `f - g = p * k`라는 뜻이다.

mathlib의 일반적인 나누어짐 `∣`를 사용한다. 아래 정의는 p = 0도
허용하지만, 교재의 정의를 적용할 때는 p ≠ 0을 따로 확인한다.
-/

section Congruence

variable {F : Type*} [Field F]

def polynomialCongruent (p f g : Polynomial F) : Prop := p ∣ f - g

example (p f g : Polynomial F) :
    polynomialCongruent p f g ↔ ∃ k : Polynomial F, f - g = p * k :=
  dvd_def

/-!
### 정리 5.1: 합동은 동치관계

모듈로 p 합동은 반사적(reflexive), 대칭적(symmetric), 추이적
(transitive)이다. 차이를 각각 0, 반대 방향의 차이의 음수, 두 차이의
합으로 나타내면 된다. 아래 성질은 p = 0인 경우에도 성립한다.
-/

theorem congruent_refl (p f : Polynomial F) : polynomialCongruent p f f := by
  simp [polynomialCongruent]

theorem congruent_symm {p f g : Polynomial F} (h : polynomialCongruent p f g) :
    polynomialCongruent p g f := by
  unfold polynomialCongruent at *
  simpa only [neg_sub] using dvd_neg.mpr h

theorem congruent_trans {p f g h : Polynomial F}
    (hfg : polynomialCongruent p f g) (hgh : polynomialCongruent p g h) :
    polynomialCongruent p f h := by
  unfold polynomialCongruent at *
  have hs := dvd_add hfg hgh
  simpa only [sub_add_sub_cancel] using hs

/-!
### 정리 5.2: 합동과 덧셈·곱셈

f ≡ g, h ≡ k (mod p)이면 f + h ≡ g + k이고 fh ≡ gk이다.
덧셈은 두 차이를 더한다. 곱셈은 `fh - gk = (f - g)h + g(h - k)`로
분해하여 각 항이 p로 나누어짐을 이용한다.
-/

theorem congruent_add {p f g h k : Polynomial F}
    (hfg : polynomialCongruent p f g) (hhk : polynomialCongruent p h k) :
    polynomialCongruent p (f + h) (g + k) := by
  unfold polynomialCongruent at *
  have hd := dvd_add hfg hhk
  convert hd using 1; ring

theorem congruent_mul {p f g h k : Polynomial F}
    (hfg : polynomialCongruent p f g) (hhk : polynomialCongruent p h k) :
    polynomialCongruent p (f * h) (g * k) := by
  unfold polynomialCongruent at *
  have hd := dvd_add (dvd_mul_of_dvd_left hfg h) (dvd_mul_of_dvd_right hhk g)
  convert hd using 1; ring

/-!
### 정의: 모듈로 p(x) 합동류

f의 합동류(congruence class 또는 residue class)는 f와 합동인 모든
다항식의 집합이다. 이를 `congruenceClass p f`로 표현한다. 합동의 정의를
풀면 이 집합은 `{f + k * p | k ∈ F[x]}`와 같다. 여기서는 집합으로
합동류를 나타내며, 몫환의 원소로 구성하지는 않는다.
-/

def congruenceClass (p f : Polynomial F) : Set (Polynomial F) :=
  {g | polynomialCongruent p g f}

example (p f g : Polynomial F) :
    g ∈ congruenceClass p f ↔ ∃ k : Polynomial F, g = f + k * p := by
  change p ∣ g - f ↔ _
  rw [dvd_def]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      g = (g - f) + f := by ring
      _ = f + k * p := by rw [hk]; ring
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-!
### 정리 5.3: 합동과 합동류의 같음

f와 g가 모듈로 p 합동일 필요충분조건은 두 합동류가 같은 것이다.
합동이면 대칭성과 추이성으로 각 집합의 원소가 서로 포함된다. 반대로
합동류가 같으면 f가 자신의 합동류에 속한다는 사실을 이용한다.
-/

theorem congruent_iff_class_eq (p f g : Polynomial F) :
    polynomialCongruent p f g ↔ congruenceClass p f = congruenceClass p g := by
  constructor
  · intro h
    ext a
    change polynomialCongruent p a f ↔ polynomialCongruent p a g
    exact ⟨fun haf => congruent_trans haf h,
      fun hag => congruent_trans hag (congruent_symm h)⟩
  · intro h
    have hf : f ∈ congruenceClass p f := congruent_refl p f
    rw [h] at hf
    exact hf

/-!
### 따름정리 5.4: 두 합동류는 서로 소이거나 같다

두 합동류가 공통 원소를 갖는다면, 그 원소가 두 대표와 각각 합동이다.
대칭성과 추이성에 의해 대표들도 합동이므로 정리 5.3에서 두 집합은 같다.
`Disjoint`는 두 집합에 공통 원소가 없다는 뜻이다.
-/

theorem congruenceClass_disjoint_or_eq (p f g : Polynomial F) :
    Disjoint (congruenceClass p f) (congruenceClass p g) ∨
      congruenceClass p f = congruenceClass p g := by
  by_cases h : Disjoint (congruenceClass p f) (congruenceClass p g)
  · exact Or.inl h
  · right
    apply (congruent_iff_class_eq p f g).mp
    rw [Set.disjoint_left] at h
    push Not at h
    obtain ⟨a, haf, hag⟩ := h
    exact congruent_trans (congruent_symm haf) hag

end Congruence

/-!
## 5.2 합동류 산술

### 정리 5.6: 대표를 바꾸어도 합과 곱의 합동류는 같다

`[f] = [g]`이고 `[h] = [k]`이면 `[f + h] = [g + k]`,
`[f * h] = [g * k]`이다. 정리 5.3으로 집합의 같음을 합동으로 바꾸고
정리 5.2를 적용한다. 이 결과는 p가 상수이거나 0인 경우에도 성립한다.
-/

noncomputable section ClassArithmetic

variable {F : Type*} [Field F]

theorem class_add_mul_well_defined (p f g h k : Polynomial F)
    (hfg : congruenceClass p f = congruenceClass p g)
    (hhk : congruenceClass p h = congruenceClass p k) :
    congruenceClass p (f + h) = congruenceClass p (g + k) ∧
      congruenceClass p (f * h) = congruenceClass p (g * k) := by
  have h₁ := (congruent_iff_class_eq p f g).mpr hfg
  have h₂ := (congruent_iff_class_eq p h k).mpr hhk
  exact ⟨(congruent_iff_class_eq p _ _).mp (congruent_add h₁ h₂),
    (congruent_iff_class_eq p _ _).mp (congruent_mul h₁ h₂)⟩

/-!
### 합동류의 덧셈과 곱셈

교재의 연산은 `[f] + [g] = [f + g]`, `[f][g] = [fg]`이다.
mathlib의 `AdjoinRoot p`는 정의상 `F[x]`를 주 아이디얼 `(p)`로 나눈
몫환(quotient ring)이다. `AdjoinRoot.mk p f`가 교재의 `[f]`에 해당한다.
이 이름은 이후 p의 근을 다룰 때 유용하지만, 여기서 p가 기약일 필요는 없다.

5.1절의 `congruenceClass p f`는 다항식들의 집합이고 `AdjoinRoot.mk p f`는
몫환의 원소이다. 아래 동치는 두 표현에서 합동류의 같음이 일치함을 보인다.
-/

example (p f g : Polynomial F) :
    AdjoinRoot.mk p f = AdjoinRoot.mk p g ↔
      congruenceClass p f = congruenceClass p g := by
  rw [AdjoinRoot.mk_eq_mk]
  exact congruent_iff_class_eq p f g

example (p f g : Polynomial F) :
    AdjoinRoot.mk p f + AdjoinRoot.mk p g = AdjoinRoot.mk p (f + g) := by
  exact ((AdjoinRoot.mk p).map_add f g).symm

example (p f g : Polynomial F) :
    AdjoinRoot.mk p f * AdjoinRoot.mk p g = AdjoinRoot.mk p (f * g) := by
  exact ((AdjoinRoot.mk p).map_mul f g).symm

/-!
### 정리 5.7: 합동류의 환과 상수 합동류

체 F와 상수가 아닌 p ∈ F[x]에 대해 몫환 `F[x]/(p)`는 항등원을 갖는
가환환이고, 상수다항식의 합동류는 F와 동형인 부분환을 이룬다.

`0 < p.natDegree`는 체 위에서 p가 상수가 아님을 나타낸다.
`AdjoinRoot.of p`는 a를 상수다항식의 합동류 `[a]`로 보내는 환
준동형이다. `AdjoinRoot.of.injective_of_degree_ne_zero`는 그 단사성을
제공한다. 공역의 `range`가 상수 합동류의 부분환이며, 단사와 상으로의
전사성을 이용해 환 동형을 구성한다. 가환환 인스턴스 자체는 p에 조건이
없어도 존재하지만, 상수 합동류에 F가 단사로 들어간다는 데는 조건이 필요하다.
-/

example (p : Polynomial F) : CommRing (AdjoinRoot p) := inferInstance

noncomputable def constantClassEquiv (p : Polynomial F) (hp : 0 < p.natDegree) :
    F ≃+* (AdjoinRoot.of p).range := by
  have hinj : Function.Injective (AdjoinRoot.of p) :=
    AdjoinRoot.of.injective_of_degree_ne_zero
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hp))
  apply RingEquiv.ofBijective (AdjoinRoot.of p).rangeRestrict
  constructor
  · intro a b hab
    exact hinj (congrArg Subtype.val hab)
  · exact (AdjoinRoot.of p).rangeRestrict_surjective

/-!
### 정리 5.8: F를 포함하는 환으로 보는 관례

교재는 정리 5.7의 동형 복제 F*와 F를 동일시하여 몫환이 F를 포함한다고
표현한다. Lean에서는 서로 다른 타입을 문자 그대로 부분집합으로 취급하지
않는다. 대신 아래 단사 환 준동형을 통해 F를 그 상수 합동류의 부분환과
동일시한다. `constantClassEquiv`가 이 부분환과의 동형을 구체적으로 준다.
-/

example (p : Polynomial F) (hp : 0 < p.natDegree) :
    Function.Injective (AdjoinRoot.of p) :=
  AdjoinRoot.of.injective_of_degree_ne_zero
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hp))

/-!
### 정리 5.9: 서로 소인 다항식의 합동류는 가역원

f와 p가 서로 소이면 `[f]`는 `F[x]/(p)`의 가역원(unit)이다. 교재는
p가 상수가 아니라고 가정하지만 아래 결론은 임의의 p에 성립한다.

mathlib의 `IsCoprime f p`는 베주 항등식(Bézout identity)
`u * f + v * p = 1`을 만족하는 u, v의 존재로 정의된다. 체 위의
다항식환에서는 `isRelPrime_iff_isCoprime`이 공약수가 모두 가역원이라는
의미의 서로 소와 이 조건을 연결한다. 몫환에서 `[p] = 0`이므로
베주 항등식은 `[f][u] = [1]`이 된다.
-/

theorem class_isUnit_of_coprime (p f : Polynomial F) (h : IsCoprime f p) :
    IsUnit (AdjoinRoot.mk p f) := by
  obtain ⟨u, v, huv⟩ := h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨AdjoinRoot.mk p u, ?_⟩
  have hm := congrArg (AdjoinRoot.mk p) huv
  simpa [map_add, map_mul, AdjoinRoot.mk_self, mul_comm] using hm

end ClassArithmetic

/-!
## 5.3 p(x)가 기약일 때 F[x]/(p(x))의 구조

### 정리 5.10: 기약성, 체, 정역의 동치

체 F와 상수가 아닌 p ∈ F[x]에 대해 다음 세 조건은 동치이다.

1. p는 기약(irreducible)이다.
2. 몫환 F[x]/(p)는 체(field)이다.
3. 몫환 F[x]/(p)는 정역(integral domain)이다.

교재에서는 기약성에서 출발하여 영이 아닌 각 합동류의 역원을 구한다.
반대로 몫환에 영인자가 없으면 `p ∣ fg`에서 `p ∣ f` 또는 `p ∣ g`를
얻는다. mathlib의 `AdjoinRoot.isField_iff_irreducible`과
`Ideal.Quotient.isDomain_iff_prime`은 이 관계를 제공한다. F[x]에서는
`UniqueFactorizationMonoid.irreducible_iff_prime`으로 기약원과 소원이
동치이다. 정역에서 기약성으로 가는 방향에는 p ≠ 0이 필요하며, 이는
교재의 상수가 아니라는 가정에서 얻는다.

`IsField`와 `IsDomain`은 기존 몫환 연산에 대한 성질이다. `Field`라는
타입 클래스는 역원 연산도 포함하므로 아래 동치식에서는 사용하지 않는다.
-/

noncomputable section IrreducibleQuotient

variable {F : Type*} [Field F]

theorem irreducible_iff_field_and_domain (p : Polynomial F) (hp : 0 < p.natDegree) :
    (Irreducible p ↔ IsField (AdjoinRoot p)) ∧
      (Irreducible p ↔ IsDomain (AdjoinRoot p)) := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  constructor
  · exact AdjoinRoot.isField_iff_irreducible.symm
  · change Irreducible p ↔ IsDomain (Polynomial F ⧸ Ideal.span {p})
    rw [Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime hp0]
    exact UniqueFactorizationMonoid.irreducible_iff_prime

/-!
### 정리 5.11: 기약 다항식의 근을 포함하는 확대체

p가 F[x]에서 기약이면 `K = F[x]/(p)`는 F의 확대체(extension field)이고,
`α = [x]`는 p의 근이다. F의 계수 a는 `AdjoinRoot.of p a = [a]`로 K에
들어간다. 이 사상은 단사이므로 F를 그 상과 동일시할 수 있다.

`AdjoinRoot.isRoot_root`는 p의 계수를 K로 옮긴 다항식에 α를 대입하면
0임을 나타낸다. 핵심은 p에 α를 대입한 결과가 `[p] = 0`이라는 것이다.
아래에서는 mathlib의 체 성질을 사용하며, 단사성과 근의 존재도 명시한다.
-/

theorem irreducible_quotient_has_root (p : Polynomial F) (hp : Irreducible p) :
    IsField (AdjoinRoot p) ∧ Function.Injective (AdjoinRoot.of p) ∧
      ∃ α : AdjoinRoot p, (p.map (AdjoinRoot.of p)).IsRoot α := by
  refine ⟨AdjoinRoot.isField_iff_irreducible.mpr hp, ?_, ?_⟩
  · exact AdjoinRoot.of.injective_of_degree_ne_zero
      (ne_of_gt (Polynomial.degree_pos_of_irreducible hp))
  · exact ⟨AdjoinRoot.root p, AdjoinRoot.isRoot_root p⟩

/-!
### 따름정리 5.12: 상수가 아닌 다항식의 근을 포함하는 확대체

f ∈ F[x]가 상수가 아니면 f의 근을 포함하는 F의 확대체가 존재한다.
먼저 `Polynomial.exists_irreducible_of_natDegree_pos`로 f의 기약 인수
p를 고른다. 정리 5.11에 의해 K = F[x]/(p)는 체이고 F가 K에 단사로
들어간다. p가 f를 나누므로 p의 근 `[x]`는 f의 근이기도 하다.

아래 명제는 임의의 타입을 새로 고르는 대신, 기약 인수 p와 그에 따른
구체적인 확대체 `AdjoinRoot p`를 함께 제공한다. 근의 조건에서 f의
계수는 `Polynomial.map`으로 F에서 K로 옮긴다.
-/

theorem nonconstant_has_root_extension (f : Polynomial F) (hf : 0 < f.natDegree) :
    ∃ p : Polynomial F, Irreducible p ∧ p ∣ f ∧
      IsField (AdjoinRoot p) ∧ Function.Injective (AdjoinRoot.of p) ∧
      ∃ α : AdjoinRoot p, (f.map (AdjoinRoot.of p)).IsRoot α := by
  obtain ⟨p, hp, hpf⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf
  obtain ⟨hfield, hinj, α, hroot⟩ := irreducible_quotient_has_root p hp
  refine ⟨p, hp, hpf, hfield, hinj, α, ?_⟩
  exact hroot.dvd (Polynomial.map_dvd (AdjoinRoot.of p) hpf)

end IrreducibleQuotient

end CKKSLean4.Hungerford.Chapter05
