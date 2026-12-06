# Build KinoWright from Python source code
Below are the steps you need to take in order to build KinoWright on your host system. For official Windows binaries, visit the KinoWright website. Users of macOS and Linux must build the apps from source on their own machines at this time.

## Windows
```python
pip install pyinstaller wxPython fonttools pillow
python -c "from PIL import Image; Image.open('icons/app.png').convert('RGBA').save('icons/app.ico', sizes=[(256,256),(128,128),(64,64),(48,48),(32,32),(16,16)])"
pyinstaller --noconfirm --clean kinowright.spec
```

## macOS
```python
pip3 install pyinstaller wxPython fonttools pillow
python3 -c "from PIL import Image; Image.open('icons/app.png').convert('RGBA').resize((1024,1024)).save('icons/app.icns')"
pyinstaller --noconfirm --clean kinowright.spec
```

## Linux
```python
sudo apt install libgtk-3-dev libsdl2-dev   # wxPython build deps; or use a prebuilt wheel for your distro
pip3 install pyinstaller wxPython fonttools
pyinstaller --noconfirm --clean kinowright.spec
```