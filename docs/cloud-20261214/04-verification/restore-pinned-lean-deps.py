from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json, subprocess
root=Path('formal-twin-cloud/lean')
manifest=json.loads((root/'lake-manifest.json').read_text())
packages=root/manifest.get('packagesDir','.lake/packages')
packages.mkdir(parents=True,exist_ok=True)
def pin(obj):
    d=packages/obj['name']
    log=Path('formal-recovery-deps-'+obj['name']+'.log')
    def run(*args):
        return subprocess.run(['git',*args],cwd=d,check=True,stdout=dest,stderr=subprocess.STDOUT)
    if d.exists():
        rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=d,text=True,stderr=subprocess.DEVNULL).strip()
        if rev==obj['rev']:
            return obj['name']+' cached'
        raise RuntimeError(f'{d}: different revision, not overwriting')
    d.mkdir()
    with log.open('w') as dest:
        run('init','-q')
        run('remote','add','origin',obj['url'])
        run('fetch','--no-tags','--depth=1','origin',obj['rev'])
        run('checkout','-q','--detach','FETCH_HEAD')
    rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=d,text=True).strip()
    assert rev==obj['rev'],(obj['name'],rev)
    return obj['name']+' '+rev
with ThreadPoolExecutor(max_workers=2) as ex:
    for r in ex.map(pin,manifest['packages']):
        print(r,flush=True)
