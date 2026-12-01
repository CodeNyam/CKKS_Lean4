# CKKS 인코딩을 위한 수학 교재 읽기 순서

## 목적과 사용 방법

발췌한 교재를 이용해 CKKS의 인코딩과 디코딩에 필요한 수학을 순서대로 복습한다. OpenMined CKKS Part 2를 다시 읽을 때 다항식, 임베딩, 격자와 반올림이 어떻게 연결되는지 이해하는 것이 목표다.

아래 순서는 첫 번째 학습 경로다. 각 단계를 완벽하게 마친 뒤에만 넘어갈 필요는 없다. 막히면 앞 단계로 돌아가고, 각 단계에서 작은 계산을 손으로 해 본 다음 필요하면 Lean으로 표현한다. 체크하지 않은 항목은 학습 완료 여부를 확인하지 않았다는 뜻이다.

`references/`는 Git에서 제외된 로컬 참고자료 폴더다. 아래 링크는 해당 자료가 같은 경로에 있는 환경에서 열 수 있다. 발췌본의 번역이나 수식이 불확실하면 원본 PDF와 대조한다. 특히 Jarvis 원분체 번역본은 발췌 PDF 2–16쪽의 시각적 대조가 아직 완료되지 않았다.

## 1. 환과 다항식

- [ ] [Hungerford 03 환](../references/Hungerford/03%20환.md): 3.1 환의 정의와 예부터 읽고, 3.2 환의 기본성질과 3.3 준동형사상을 살펴본다. 처음에는 정수와 정수 합동류의 예에 집중한다.
- [ ] [Hungerford 04 F[x]에서의 산술](../references/Hungerford/04%20F%5Bx%5D에서의%20산술.md): 4.1 다항식의 산술과 나눗셈 알고리즘을 우선 읽는다. 4.3 기약 다항식과 4.4 다항식의 근도 이후에 살펴본다.

**CKKS와의 연결:** CKKS에서는 정수 계수 다항식과 그 연산을 사용한다. 교재의 나눗셈 알고리즘은 계수가 체 $F$에 있다는 가정에 주의한다. 정수 계수에서 모든 다항식 나눗셈이 같은 방식으로 가능한 것은 아니다.

**확인:** 정수가 환인 이유를 설명하고, $(X+1)(X-1)$을 전개해 본다. 가환환과 곱셈 항등원의 의미도 구분한다.

## 2. 합동과 몫환

- [ ] [Hungerford 05 F[x]에서의 합동관계와 합동류 산술](../references/Hungerford/05%20F%5Bx%5D에서의%20합동관계와%20합동류%20산술.md): 5.1 합동과 합동류, 5.2 합동류 산술을 차례로 읽는다.
- [ ] [Hungerford 06 아이디얼과 몫환](../references/Hungerford/06%20아이디얼과%20몫환.md): 6.1 아이디얼과 합동관계, 6.2 몫환과 준동형사상을 읽는다.

**CKKS와의 연결:** 다항식을 $X^N+1$로 나눈 나머지처럼 대표할 수 있는 몫환을 이해하는 단계다. 실제 CKKS에서는 계수 모듈러스도 별도로 다룬다.

**확인:** $X^2+1$에 대한 몫환에서 $X^2=-1$이 되는 이유를 설명하고, $(X+1)^2$를 간단히 나타내 본다.

## 3. 체의 확장과 수체

- [ ] [Hungerford 11 체의 확장](../references/Hungerford/11%20체의%20확장.md): 11.1에서 벡터공간과 기저를 필요한 만큼 복습하고, 11.2 단순확대체와 11.3 대수적확대체를 살펴본다.
- [ ] [Jarvis Number Fields 한국어 번역](../references/Frazer%20Jarvis/Number%20Fields.ko.md): 2.1 대수적 수, 2.2 최소다항식, 2.4 수체를 먼저 읽는다. 이어서 2.5 정수성과 2.7 수체의 정수환을 살펴본다.

**CKKS와의 연결:** 유리수에 다항식의 근을 추가해 만든 수체와 그 안의 정수환은 인코딩에 쓰이는 대수적 구조를 이해하는 바탕이다.

**확인:** $\mathbb Q(\sqrt 2)$의 원소를 $a+b\sqrt 2$로 표현하고, $\sqrt 2$의 최소다항식을 생각해 본다.

## 4. 임베딩과 원분체

- [ ] [Jarvis Fields, Discriminants and Integral Bases](../references/Frazer%20Jarvis/Fields%2C%20Discriminants%20and%20Integral%20Bases.md): 3.1 임베딩을 먼저 읽고, 3.4 정수기저를 살펴본다. 중간 내용이 필요하면 돌아가서 확인한다.
- [ ] [Jarvis Cyclotomic Fields 한국어 번역](../references/Frazer%20Jarvis/Cyclotomic%20Fields%20and%20the%20Fermat%20Equation.ko.md): 9.1 정의에서 1의 거듭제곱근과 원분다항식, 원분체를 읽는다.

**CKKS와의 연결:** 임베딩(embedding)은 수체의 원소를 다른 체의 원소에 대응시키는 사상이다. 여러 임베딩을 함께 보는 관점이 정준 임베딩(canonical embedding)으로 이어진다. 원분체는 CKKS의 대표적인 구성에서 사용된다.

**확인:** $\mathbb Q(\sqrt 2)$에서 $\sqrt 2$를 각각 $\sqrt 2$와 $-\sqrt 2$로 보내는 두 대응을 생각해 본다. 이어서 $X^2+1$의 두 복소근을 구한다.

## 5. 직교기저, 노름과 격자

- [ ] [Strang I.5 직교행렬과 직교 부분공간](../references/Gilbert%20Strang/I.5%20Orthogonal%20Matrices%20and%20Subspaces.ko.md): 직교와 직교기저를 우선 복습한다.
- [ ] [Strang I.11 벡터, 함수, 행렬의 노름](../references/Gilbert%20Strang/I.11%20Norms%20of%20Vectors%20and%20Functions%20and%20Matrices.ko.md): 벡터의 노름(norm)과 내적을 우선 읽는다. 복소수 벡터의 에르미트 내적은 필요할 때 별도로 확인한다.
- [ ] [Jarvis Lattices and Geometrical Methods](../references/Frazer%20Jarvis/Lattices%20and%20Geometrical%20Methods.md): 7.1 격자를 읽고, 필요하면 7.2 수체의 기하학을 살펴본다.

**CKKS와의 연결:** 격자(lattice)와 그 기저를 이해하면 인코딩에서 연속적인 값을 격자점으로 근사하는 과정을 살펴볼 수 있다. 반올림은 근사 오차를 만든다.

**확인:** $\mathbb Z^2$에서 $(1.2, 2.7)$에 가까운 격자점을 찾고, 원래 점과의 차이 벡터를 계산한다. 이는 직관을 위한 예시이며 CKKS 인코딩 전체는 아니다.

## 6. CKKS 인코딩 다시 연결하기

- [ ] [OpenMined CKKS Explained Part 2](https://openmined.org/blog/ckks-explained-part-2-ckks-encoding-and-decoding/)를 다시 읽는다.
- [ ] 복소수 벡터의 켤레 확장, 스케일링, 격자 반올림, 역 정준 임베딩과 디코딩을 순서대로 설명해 본다.
- [ ] 각 단계가 어떤 공간의 값을 어느 공간으로 옮기는지, 반올림 때문에 어디서 오차가 생기는지 표시한다. 블로그의 교육용 단순화와 일반적인 CKKS 구현은 구분한다.

## 지금 시작할 곳

Hungerford **3.1 환의 정의와 예**부터 시작한다. 환의 공리와 정수·정수 합동류의 예를 읽고, 덧셈과 곱셈에 어떤 규칙이 필요한지 자기 말로 설명해 본다. 그다음 3.2와 3.3으로 진행한다.
