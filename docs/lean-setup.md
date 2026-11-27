# Lean 4 개발 환경 설치

# 목적

> CKKS의 수학적 정의와 정리를 Lean 4로 작성하고 검사하기 위한 환경 구성

이 문서는 Linux 환경을 기준으로 작성했다. Git, curl, Elan, Lean, Lake, mathlib과 VS Code 확장을 사용한다.

# 사전 조사

## 각 도구의 역할

| 도구 | 역할 |
| --- | --- |
| Git | 프로젝트와 mathlib 등 의존성의 소스 코드를 내려받음 |
| curl | 설치 스크립트 등 필요한 파일을 내려받음 |
| Elan | 프로젝트에 맞는 Lean 도구 모음(toolchain)을 설치하고 버전을 선택 |
| Lean 4 | 정의와 정리, 증명을 작성하고 검사하는 언어 및 증명 보조 도구 |
| Lake | Lean 프로젝트의 빌드와 의존성을 관리하는 도구. Lean 도구 모음에 포함됨 |
| mathlib | Lean으로 작성된 수학 정의와 정리의 라이브러리 |
| VS Code Lean 4 확장 | 편집기에서 증명 상태와 오류를 확인하는 도구 |

의존 관계는 다음과 같다.

```text
Git · curl → Elan → Lean 도구 모음(Lean + Lake)
                         ↓
                 Lake 프로젝트 → mathlib
```

mathlib은 Lean 자체를 사용하는 데 필수는 아니지만, 이 프로젝트에서는 수학 정의와 정리를 재사용하기 위해 필요하다.

## 프로젝트의 버전

2026년 11월 27일 설치 및 빌드 확인 기준.

- Elan: 4.4.0
- Lean: 4.36.0
- Lake: 5.0.0-src+611c117 (Lean 4.36.0에 포함)
- mathlib: v4.36.0
- VS Code Lean 4 확장: v0.0.242

`lean-toolchain`은 이 프로젝트에서 사용할 Lean 버전을 지정한다. `lakefile.toml`은 mathlib 버전을 지정하고, `lake-manifest.json`은 의존성의 정확한 리비전(revision)을 기록한다.

Elan의 기본 버전과 프로젝트 버전은 다를 수 있다. 프로젝트 폴더에서는 `lean-toolchain`에 지정된 버전이 사용된다.

# 설치

## 1. Git과 curl 확인

```bash
git --version
curl --version
```

설치되어 있지 않은 경우 Ubuntu에서는 다음 명령으로 설치할 수 있다.

```bash
sudo apt update
sudo apt install git curl
```

## 2. Elan 설치

이미 설치되어 있는지 먼저 확인한다.

```bash
elan --version
```

명령을 찾을 수 없다면 공식 설치 스크립트를 실행한다.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

설치 중 선택지가 나오면 `1`을 입력해 기본 설정으로 진행한다. 설치 후 현재 터미널에 경로(PATH)를 적용한다.

```bash
source "$HOME/.elan/env"
elan --version
```

새 터미널에서 `elan`을 찾지 못하는 경우에도 위 `source` 명령을 실행한다.

## 3. Lean과 Lake 설치

```bash
elan default leanprover/lean4:stable
lean --version
lake --version
```

첫 명령은 기본 도구 모음을 안정판으로 지정한다. 처음 `lean --version`을 실행하면 해당 도구 모음을 내려받을 수 있다. Lake는 Lean과 함께 설치되므로 별도 설치가 필요 없다.

Ex. 이번 환경의 확인 결과

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, ...)
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
```

`stable`이 가리키는 버전은 시간이 지나면 달라질 수 있다. 이 저장소에서는 다음 단계에서 `lean-toolchain`의 4.36.0이 선택된다.

## 4. VS Code 확장 설치

VS Code가 이미 설치된 경우:

```bash
code --install-extension leanprover.lean4
```

또는 VS Code 확장 탭에서 `lean4`를 검색하고 게시자가 `leanprover`인 Lean 4 확장을 설치한다.

설치 후 `.lean` 파일을 열면 Lean InfoView에서 현재 증명 목표와 오류를 확인할 수 있다.

## 5. 이 프로젝트의 mathlib 준비

저장소를 받은 뒤 프로젝트 루트로 이동한다. 경로는 저장한 위치에 맞게 바꾼다.

```bash
cd /path/to/CKKS_Lean4
lean --version
lake --version
```

프로젝트에서 Lean 4.36.0을 처음 사용하는 경우 Elan이 해당 버전을 내려받는다.

다음 명령은 `lake-manifest.json`에 기록된 의존성과 mathlib의 빌드 캐시를 준비한다.

```bash
lake exe cache get
```

캐시(cache)는 미리 컴파일된 파일이다. 이를 내려받으면 mathlib 전체를 직접 컴파일하는 시간을 줄일 수 있다. 최초 실행에는 네트워크, 저장 공간과 시간이 필요하다. `.lake/`에는 의존성과 빌드 결과가 저장된다.

이번 초기 설정에서는 `lake update`로 의존성을 생성했고, mathlib의 업데이트 과정에서 캐시도 내려받았다. 기존 설정으로 다시 환경을 준비할 때는 위의 `lake exe cache get`을 사용한다. `lake update`는 의존성 리비전을 바꿀 수 있으므로 단순 재현을 위해 실행할 필요는 없다.

# 설치 확인

프로젝트 루트에서 빌드한다.

```bash
lake build
```

`Build completed successfully`가 출력되면 프로젝트 빌드가 성공한 것이다.

현재 `ckks-lean4/CKKSLean4/PractiveLean4.lean`에는 다음 확인용 증명이 있다.

- 자연수의 덧셈 교환법칙: `a + b = b + a`
- 정수의 다항식 항등식: `(a + b)² = a² + 2ab + b²`

첫 번째는 기존 정리 `Nat.add_comm`을 사용한다. 두 번째는 `ring` 전술(tactic)로 항등식을 증명한다. 두 예제는 환경 확인용이며 CKKS의 정확성이나 보안성을 증명하지 않는다.

이 연습 파일에는 결합법칙 증명과 나머지 연산 예제도 있다. 개별 파일은 `lake env lean ckks-lean4/CKKSLean4/PractiveLean4.lean`으로 검사할 수 있다.

## Lean 파일 구성

`lakefile.toml`은 `ckks-lean4/`를 Lean 소스 디렉터리로 지정한다. `ckks-lean4/CKKSLean4.lean`은 라이브러리의 루트 모듈이며, `CKKSLean4/` 아래의 모듈을 `import`한다. 예를 들어 `CKKSLean4/Encoding.lean`을 추가하면 루트 모듈에 `import CKKSLean4.Encoding`을 추가해 기본 빌드에 연결할 수 있다.

## Lean InfoView로 증명 상태 확인

Lean InfoView는 VS Code에서 현재 커서 위치의 증명 목표와 메시지를 보여 주는 화면이다.

1. VS Code에서 프로젝트 폴더를 열고 `ckks-lean4/CKKSLean4/PractiveLean4.lean`을 연다.
2. Lean InfoView 버튼을 누른다. 찾기 어렵다면 `Ctrl + Shift + P`를 누르고 `Lean 4: Open InfoView`를 검색한다.
3. 정리와 증명의 여러 위치로 커서를 옮기며 오른쪽 화면이 어떻게 바뀌는지 확인한다.

Ex. 정리 이름 근처에서 볼 수 있는 내용

```text
CKKSLean4.lean:12:10
Expected type
⊢ ∀ (a b : ℕ), a + b = b + a
```

| 표시 | 의미 |
| --- | --- |
| `CKKSLean4.lean:12:10` | 파일 이름과 현재 커서의 줄·열 위치. 파일을 수정하면 위치가 달라질 수 있다. |
| `Expected type` | 해당 위치에서 Lean이 기대하는 타입. 이 예에서는 정리 전체의 명제를 보여 준다. |
| `⊢` | Lean이 보여 주는 판단이나 목표의 시작을 표시한다. |
| `∀` | “모든 …에 대해”라는 뜻이다. |
| `(a b : ℕ)` | `a`와 `b`가 자연수라는 뜻이다. |
| `a + b = b + a` | 덧셈 순서를 바꾸어도 결과가 같다는 명제다. |

전체 뜻은 “모든 자연수 `a`, `b`에 대해 `a + b = b + a`이다”이다. `Expected type`은 커서 위치의 기대 타입을 보여 주며, 증명 안에서 표시되는 남은 목표와는 구분한다.

### 증명 전후 살펴보기

```lean
theorem addition_commutes (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

`by` 다음의 증명 부분에 커서를 놓으면 증명해야 할 목표를 볼 수 있다. `exact Nat.add_comm a b` 뒤로 커서를 옮겼을 때 목표가 해결되었다면 `No goals`가 표시된다. 표시 내용은 커서 위치에 따라 달라진다.

### Messages와 All Messages

- `Messages (ℹ 1)`: 현재 위치와 관련된 정보 메시지가 하나 있다는 뜻이다. 표시된 `파일명:줄:열`은 메시지가 연결된 위치다.
- `Goals accomplished!`: 해당 위치에서 증명 목표를 모두 해결했다는 메시지다.
- `All Messages`: 파일 전체의 오류·경고·정보 메시지를 모아 보는 영역이다. 옆의 삼각형으로 펼치거나 접을 수 있다.

InfoView의 증명 상태 확인과 별도로, 프로젝트 전체는 루트에서 `lake build`를 실행해 검사한다.

# 참고 자료

- [Lean 공식 설치 안내](https://lean-lang.org/install/manual/)
- [mathlib 프로젝트 및 빌드 캐시 안내](https://reservoir.lean-lang.org/%40leanprover-community/mathlib)
- [mathlib v4.36.0 릴리스](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)
